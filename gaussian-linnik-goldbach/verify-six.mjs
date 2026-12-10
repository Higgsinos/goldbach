import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

// All rounded bounds are integers in a fixed-point scale. ceilDiv is used
// only with nonnegative numerators and positive denominators.
const ceilDiv = (n, d) => (n + d - 1n) / d;

function floorSqrt(n) {
    if (n < 2n) return n;
    let root = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
    for (;;) {
        const next = (root + n / root) / 2n;
        if (next >= root) return root;
        root = next;
    }
}

function ceilingSqrt(n) {
    const root = floorSqrt(n);
    return root * root === n ? root : root + 1n;
}

export function dyadicCosineBounds(modulus, scale) {
    let lower = [scale, 0n, -scale, 0n];
    let upper = lower.slice();
    for (let size = 8; size <= modulus; size *= 2) {
        const quarter = size / 4;
        const firstLower = [];
        const firstUpper = [];
        for (let j = 0; j <= quarter; j++) {
            firstLower.push(floorSqrt(((scale + lower[j]) * scale) / 2n));
            firstUpper.push(ceilingSqrt(ceilDiv((scale + upper[j]) * scale, 2n)));
        }
        lower = [];
        upper = [];
        for (let j = 0; j < size; j++) {
            const index = Math.min(j, size - j);
            if (index <= quarter) {
                lower.push(firstLower[index]);
                upper.push(firstUpper[index]);
            } else {
                lower.push(-firstUpper[2 * quarter - index]);
                upper.push(-firstLower[2 * quarter - index]);
            }
        }
    }
    return { lower, upper };
}

function exponentialUpperTable(radius, scale) {
    // Enclose exp(1/1000) using terms 0 through 8. The tail is smaller
    // than twice term 9, since all successive ratios are at most 1/1000.
    let denominator = 1n;
    let stepLower = scale;
    let stepUpper = scale;
    for (let term = 1; term <= 8; term++) {
        denominator *= 1000n * BigInt(term);
        stepLower += scale / denominator;
        stepUpper += ceilDiv(scale, denominator);
    }
    stepUpper += ceilDiv(2n * scale, 9000n * denominator);

    const table = Array(2 * radius + 1);
    table[radius] = scale;
    let positiveLower = scale;
    let positiveUpper = scale;
    for (let step = 1; step <= radius; step++) {
        positiveLower = positiveLower * stepLower / scale;
        positiveUpper = ceilDiv(positiveUpper * stepUpper, scale);
        table[radius + step] = positiveUpper;
        table[radius - step] = ceilDiv(scale * scale, positiveLower);
    }
    return table;
}

export function verifyBlockMoment(
    block = 20, numeratorT = 22, denominatorT = 25, bound = 213,
    { direction = 0, endpointGrid = 1 } = {},
) {
    const fiberSide = 2 ** (block / 2);
    const modulus = fiberSide * endpointGrid;
    const mask = modulus - 1;
    // The direction is direction * pi / 8. The grids used here have
    // modulus divisible by 16, so the direction is an exact shift.
    const offset = direction * modulus / 16;
    const cosineScale = 10n ** 9n;
    const cosine = dyadicCosineBounds(modulus, cosineScale).upper.map(Number);
    const radius = Math.ceil(block * 1000 * numeratorT / denominatorT);
    const counts = new Uint32Array(2 * radius + 1);
    const nonzeroBins = new Uint32Array(counts.length);
    const denominator = denominatorT * Number(cosineScale);
    const expScale = 10n ** 30n;
    const expUpper = exponentialUpperTable(radius, expScale);
    const boundTotal = BigInt(bound) * BigInt(fiberSide ** 2) * expScale;
    // For each given endpoint in the grid, sum over one fiber of
    // multiplication by (1+i)^block. Its unit rotation permutes the grid.
    for (let u = 0; u < endpointGrid; u++) {
        for (let v = 0; v < endpointGrid; v++) {
            let binCount = 0;
            for (let a = u; a < modulus; a += endpointGrid) {
                for (let b = v; b < modulus; b += endpointGrid) {
                    let x = a;
                    let y = b;
                    let sum = 0;
                    for (let j = 0; j < block; j++) {
                        sum += cosine[(x - offset) & mask];
                        const difference = x - y;
                        y = (x + y) & mask;
                        x = difference & mask;
                    }
                    // Round 1000 * t * the cosine sum up to an integer.
                    const numerator = numeratorT * 1000 * sum;
                    const remainder = numerator % denominator;
                    const bin = radius + (numerator - remainder) / denominator + Number(remainder > 0);
                    if (counts[bin]++ === 0) nonzeroBins[binCount++] = bin;
                }
            }
            let sumUpper = 0n;
            let count = 0;
            for (let index = 0; index < binCount; index++) {
                const bin = nonzeroBins[index];
                sumUpper += BigInt(counts[bin]) * expUpper[bin];
                count += counts[bin];
                counts[bin] = 0;
            }
            assert.equal(count, fiberSide ** 2);
            assert(sumUpper < boundTotal);
        }
    }
    const gridLabel = endpointGrid === 1 ? "" : `, direction ${direction}π/8 on ${endpointGrid}×${endpointGrid} grid`;
    console.log(`${block}-step exponential moment at t = ${numeratorT}/${denominatorT}${gridLabel}: < ${bound}`);
}

function leastPrimeFactors(limit) {
    const least = new Uint32Array(limit + 1);
    for (let p = 2; p <= limit; p++) {
        if (least[p] !== 0) continue;
        least[p] = p;
        for (let n = p * p; n <= limit; n += p) {
            if (least[n] === 0) least[n] = p;
        }
    }
    return least;
}

function mod(n, p) {
    const remainder = n % p;
    return remainder >= 0 ? remainder : remainder + p;
}

function modPower(base, exponent, p) {
    let result = 1;
    while (exponent > 0) {
        if (exponent % 2 === 1) result = (result * base) % p;
        base = (base * base) % p;
        exponent = Math.floor(exponent / 2);
    }
    return result;
}

function gaussianPowerIsOne(exponent, p) {
    let real = 1;
    let imaginary = 0;
    let x = 1;
    let y = 1;
    while (exponent > 0) {
        if (exponent % 2 === 1) {
            const nextReal = mod(real * x - imaginary * y, p);
            imaginary = mod(real * y + imaginary * x, p);
            real = nextReal;
        }
        const nextX = mod(x * x - y * y, p);
        y = mod(2 * x * y, p);
        x = nextX;
        exponent = Math.floor(exponent / 2);
    }
    return real === 1 && imaginary === 0;
}

function multiplicativeOrder(multiple, powerIsOne, least) {
    let remaining = multiple;
    let order = multiple;
    while (remaining > 1) {
        const prime = least[remaining];
        while (remaining % prime === 0) remaining /= prime;
        while (order % prime === 0 && powerIsOne(order / prime)) order /= prime;
    }
    return order;
}

export function verifyRomanovSum() {
    const normLimit = 1_000_000;
    const orderLimit = 20_000;
    const least = leastPrimeFactors(normLimit);
    const scale = 10n ** 24n;
    const lower = Array(orderLimit + 1).fill(scale);
    const upper = Array(orderLimit + 1).fill(scale);

    function includePrimeIdeal(order, norm) {
        const denominator = BigInt(norm - 2);
        const numerator = denominator + 1n;
        for (let exponent = order; exponent <= orderLimit; exponent += order) {
            lower[exponent] = lower[exponent] * numerator / denominator;
            upper[exponent] = ceilDiv(upper[exponent] * numerator, denominator);
        }
    }

    for (let p = 3; p <= normLimit; p += 2) {
        if (least[p] !== p) continue;
        if (p % 4 === 1) {
            let nonresidue = 2;
            while (modPower(nonresidue, (p - 1) / 2, p) !== p - 1) nonresidue++;
            const rootOfMinusOne = modPower(nonresidue, (p - 1) / 4, p);
            for (const value of [1 + rootOfMinusOne, 1 - rootOfMinusOne]) {
                const residue = mod(value, p);
                const order = multiplicativeOrder(
                    p - 1, (n) => modPower(residue, n, p) === 1, least,
                );
                includePrimeIdeal(order, p);
            }
        } else if (p * p <= normLimit) {
            // (1+i)^4 = -4, so 4(p-1) is a multiple of the order.
            const order = multiplicativeOrder(
                4 * (p - 1), (n) => gaussianPowerIsOne(n, p), least,
            );
            includePrimeIdeal(order, p * p);
        }
    }

    // Products A(e) are now enclosed. Subtract the contributions of
    // proper divisors to enclose the weight of exact order e.
    assert(upper.slice(1).every((value) => value < 41n * scale / 10n));
    let totalUpper = 0n;
    for (let e = 1; e <= orderLimit; e++) {
        const lowerExact = lower[e] > 0n ? lower[e] : 0n;
        const upperExact = upper[e];
        assert(upperExact >= lowerExact);
        totalUpper += ceilDiv(upperExact, BigInt(e));
        for (let multiple = 2 * e; multiple <= orderLimit; multiple += e) {
            lower[multiple] -= upperExact;
            upper[multiple] -= lowerExact;
        }
    }
    assert(totalUpper < 1434n * scale / 1000n);
    console.log("Truncated Romanov sum: < 1.434; maximum product: < 4.1");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
    verifyBlockMoment();
    verifyRomanovSum();
}
