import assert from "node:assert/strict";
import { dyadicCosineBounds, verifyBlockMoment, verifyRomanovSum } from "./verify-six.mjs";

const normLimit = 150;
const scale = 10n ** 12n;
const correctionNumerator = 7n;
const correctionDenominator = 25n;
const radius = 774;
const maxImaginary = 583;
const endpointGrid = 32;

// Direction in units of pi/8, projection threshold in thousandths,
// t numerator and denominator, upper bound for the grid moment,
// and an upper bound for its logarithm in thousandths.
const directions = [
    [1, 757, 11, 10, 62, 4128],
    [2, 663, 8, 5, 601, 6399],
    [3, 601, 2, 1, 2475, 7814],
    [4, maxImaginary, 23, 10, 9750, 9186],
    [5, 619, 2, 1, 3490, 8158],
    [6, 640, 9, 5, 1510, 7320],
    [8, 677, 7, 5, 195, 5273],
];

function verifyLogUpper(value, exponent, exponentDenominator = 1000) {
    // A truncated exponential series rounded down certifies log(value) < b.
    const precision = 10n ** 30n;
    let term = precision;
    let total = term;
    for (let k = 1n; k <= 60n; k++) {
        term = term * BigInt(exponent) / (BigInt(exponentDenominator) * k);
        total += term;
    }
    assert(total > precision * BigInt(value));
}

function verifyDeviations() {
    verifyLogUpper(2, 6932, 10000);
    assert(418 * 10000 > 602 * 6932);
    verifyBlockMoment(24, 19, 20, 2010);
    verifyLogUpper(2010, 7606);
    // .774 * (1 - (pi/256)^2/2) > .7739, using pi^2 < 10.
    assert(radius * 10 * (2 * 256 ** 2 - 10) > 7739 * 2 * 256 ** 2);
    assert(19 * 7739 * 24 - 7606 * 20 * 10 > 418 * 20 * 24 * 10);

    const gridSquare = endpointGrid ** 2;
    for (const [direction, threshold, tNum, tDen, bound, logCeiling] of directions) {
        verifyBlockMoment(10, tNum, tDen, bound, { direction, endpointGrid });
        verifyLogUpper(bound, logCeiling);
        // The logarithm of the continuum moment may exceed the grid
        // bound by at most pi^2 * t / endpointGrid^2.
        assert(10 * gridSquare * tNum * threshold - gridSquare * tDen * logCeiling - 10000 * tNum
            > 418 * 10 * gridSquare * tDen);
    }
}

function verifySmallValueBound() {
    const { lower: cosine } = dyadicCosineBounds(16, scale);
    const radial = BigInt(radius) * scale / 1000n;
    const correction = correctionNumerator * scale ** 2n / correctionDenominator;
    const limit = 165n ** 2n * scale ** 10n;
    assert(4n * correction ** 5n * 1000n ** 2n < limit);

    // For y in a strip, bound |x| separately on the two half-planes.
    // Then use |w^3(w^2-c)|^2 = u^3((u-c)^2+4cy^2), u=|w|^2.
    for (let y = 0; y < maxImaginary; y++) {
        const lowerY = BigInt(y) * scale / 1000n;
        const upperY = BigInt(y + 1) * scale / 1000n;
        const bounds = [radial, radial];
        for (const [direction, threshold] of directions) {
            if (direction === 4) continue;
            const sineLower = cosine[Math.abs(direction - 4)];
            const cosineLower = cosine[Math.min(direction, 8 - direction)];
            const numerator = BigInt(threshold) * scale ** 2n / 1000n - lowerY * sineLower;
            assert(numerator >= 0n);
            const bound = (numerator + cosineLower - 1n) / cosineLower;
            const side = Number(direction > 4);
            if (bound < bounds[side]) bounds[side] = bound;
        }
        const upperX = bounds[0] > bounds[1] ? bounds[0] : bounds[1];
        const boxSquare = upperX ** 2n + upperY ** 2n;
        const u = boxSquare < radial ** 2n ? boxSquare : radial ** 2n;
        if (u < correction) continue;
        const polynomialSquare = u ** 3n * ((u - correction) ** 2n + 4n * correction * upperY ** 2n);
        assert(polynomialSquare * 1000n ** 2n < limit);
    }
    assert(165n * (3n * 1468n + 342n) < 784n * 1000n);
    console.log("Small-value polynomial < 0.165; normalized error < 0.784");
}

// Only odd prime ideals occur in the normalized singular series.
const primeIdeals = [];
for (let p = 3; p <= normLimit; p += 2) {
    let prime = true;
    for (let d = 3; d * d <= p; d += 2) {
        if (p % d === 0) prime = false;
    }
    if (!prime) continue;
    if (p % 4 === 1) {
        let root = 1;
        while (root * root % p !== p - 1) root++;
        primeIdeals.push({ p, root, norm: p }, { p, root: p - root, norm: p });
    } else if (p * p <= normLimit) {
        primeIdeals.push({ p, root: null, norm: p * p });
    }
}
primeIdeals.sort((a, b) => a.norm - b.norm);

function localContribution(idealFactors, norm) {
    // Encode the CRT ring by its coordinates over the residue fields.
    // An inert factor has real and imaginary coordinates over F_p.
    const radices = idealFactors.flatMap(({ p, root }) => root === null ? [p, p] : [p]);
    const places = [1];
    for (const radix of radices) places.push(places.at(-1) * radix);
    assert.equal(places.at(-1), norm);
    const digit = (n, j) => Math.floor(n / places[j]) % radices[j];
    const encode = (digits) => digits.reduce((sum, d, j) => sum + d * places[j], 0);

    const first = encode(idealFactors.flatMap(({ root }) => root === null ? [1, 0] : [1]));
    const orbit = [];
    let point = first;
    do {
        orbit.push(point);
        assert(orbit.length <= norm);
        const digits = [];
        for (const { p, root } of idealFactors) {
            const j = digits.length;
            const real = digit(point, j);
            if (root === null) {
                const imaginary = digit(point, j + 1);
                digits.push((real - imaginary + p) % p, (real + imaginary) % p);
            } else {
                digits.push(real * (1 + root) % p);
            }
        }
        point = encode(digits);
    } while (point !== first);

    const translations = orbit.map((a) => Array.from({ length: norm }, (_, b) =>
        encode(radices.map((p, j) => (digit(a, j) + digit(b, j)) % p))));
    let counts = Array(norm).fill(0n);
    counts[0] = 1n;
    let countsAtFive;
    for (let k = 1; k <= 7; k++) {
        const next = Array(norm).fill(0n);
        for (const translation of translations) {
            for (let b = 0; b < norm; b++) next[translation[b]] += counts[b];
        }
        counts = next;
        if (k === 5) countsAtFive = counts;
    }
    const order = BigInt(orbit.length);
    const total = order ** 7n;
    assert.equal(counts.reduce((sum, count) => sum + count, 0n), total);
    assert.equal(countsAtFive.reduce((sum, count) => sum + count, 0n), order ** 5n);
    let minCount = correctionDenominator * total;
    for (let b = 0; b < norm; b++) {
        const count = correctionDenominator * counts[b] - correctionNumerator * order ** 2n * countsAtFive[b];
        if (count < minCount) minCount = count;
    }
    const weightDenominator = idealFactors.reduce((prod, f) => prod * BigInt(f.norm - 2), 1n);
    const numerator = minCount * scale;
    const denominator = correctionDenominator * total * weightDenominator;
    return {
        signedLower: numerator / denominator - BigInt(numerator % denominator < 0n),
        romanovLower: scale / (order * weightDenominator),
    };
}

function verifyMajorConstant() {
    let signedLower = (correctionDenominator - correctionNumerator) * scale / correctionDenominator;
    let romanovLower = scale;
    function includeFactors(start, chosen, norm) {
        for (let index = start; index < primeIdeals.length; index++) {
            const factor = primeIdeals[index];
            const nextNorm = norm * factor.norm;
            if (nextNorm > normLimit) break;
            chosen.push(factor);
            const contribution = localContribution(chosen, nextNorm);
            signedLower += contribution.signedLower;
            romanovLower += contribution.romanovLower;
            includeFactors(index + 1, chosen, nextNorm);
            chosen.pop();
        }
    }
    includeFactors(0, [], 1);
    assert(signedLower > 834n * scale / 1000n);
    assert(romanovLower > 1398n * scale / 1000n);
    assert(834n * correctionDenominator - correctionNumerator * (1468n - 1398n)
        > 814n * correctionDenominator);
    console.log("Signed major factor > 0.814 after the Romanov tail");
}

verifyDeviations();
verifyRomanovSum();
verifySmallValueBound();
verifyMajorConstant();
