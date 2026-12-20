# Analytic sources

Nine files are reproduced byte for byte from the [Change of Basis Project](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/tree/386c0473ece2a12587eaa507856d592db79d7045) at revision `386c0473ece2a12587eaa507856d592db79d7045`. The [source manifest](sources.json) records their paths and SHA-256 digests. The build checks each digest before reading the import graph.

| Local file or directory | Upstream path | Role |
| --- | --- | --- |
| [BetaSharp.lean](../Proof/BetaSharp.lean) | `lean/BetaSharp.lean` | Limits of smooth tests, explicit formulae and bounds on sums over zeros |
| [IndependentAnalytic.lean](../Proof/OnePlusTwoGRH/Release/IndependentAnalytic.lean) | `lean/OnePlusTwoGRH/Release/IndependentAnalytic.lean` | Analytic inputs for the principal term |
| [PrincipalFrozen.lean](../Proof/OnePlusTwoGRH/Release/PrincipalFrozen.lean) | `lean/OnePlusTwoGRH/Release/PrincipalFrozen.lean` | Zeta symmetry and the principal character estimates |
| [PrincipalQuadratic.lean](../Proof/OnePlusTwoGRH/Release/PrincipalQuadratic.lean) | `lean/OnePlusTwoGRH/Release/PrincipalQuadratic.lean` | Quadratic smoothing at conductor one |
| [Conjectures/Goldbach](../Proof/Conjectures/Goldbach/) | `ThirdParty/Conjectures/Goldbach/` | Five files listed below |

The [upstream notice](NOTICE) describes the entire upstream distribution. Its references to `ThirdParty/LICENSE` and `ThirdParty/ATTRIBUTION.md` correspond to the [identical license text](../LICENSE) and [full upstream attribution](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/ThirdParty/ATTRIBUTION.md). Only the nine modules above are included here. Other pieces of that distribution, including its finite verification, are outside this import graph.

## Goldbach Proofs

The following credit records are adapted from the upstream attribution. The five modules also match [Goldbach Proofs at revision `e06d8c0c836700282de992d9e02bc9a7bd2a370a`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e06d8c0c836700282de992d9e02bc9a7bd2a370a/lean/Conjectures/Goldbach). The source headers preserve the original acknowledgments and notices.

| Module under `Conjectures.Goldbach` | Original path | Platform contributor and recorded history | Role |
| --- | --- | --- | --- |
| [`GmDirichletZeroCount`](../Proof/Conjectures/Goldbach/GmDirichletZeroCount.lean) | `lean/Conjectures/Goldbach/GmDirichletZeroCount.lean` | lokinko (`@lokinko`), recorded on verification commit `ac665117273a759cee232ae3969b22e2bf1764ea`. The PR that first added the assembled file could not be traced. The source header credits the earlier contributions listed below. [Commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ac665117273a759cee232ae3969b22e2bf1764ea) | Explicit zero counts for primitive Dirichlet characters. |
| [`GmSmoothedExplicitFormula`](../Proof/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean) | `lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean` | zsc907 (`@zsc907`), recorded on verification commit `9a866cfbe10594fd475c97a886b79d2023671728`. An original PR and any earlier submitter could not be traced in the available Git history. [Commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9a866cfbe10594fd475c97a886b79d2023671728) | Smoothed explicit formulas for the Dirichlet prime sums. |
| [`GmSmoothingKernelMellin`](../Proof/Conjectures/Goldbach/GmSmoothingKernelMellin.lean) | `lean/Conjectures/Goldbach/GmSmoothingKernelMellin.lean` | SaladDay (`@saladday`), recorded on merge commit `d94d786df7595da1d97a53ecb70cd20359dc709a`. [PR #4750](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4750) | Mellin transform identities and estimates for the smoothing kernel. Required by the explicit formula module's import header. |
| [`RhSchoenfeldPsi`](../Proof/Conjectures/Goldbach/RhSchoenfeldPsi.lean) | `lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean` | Yuanhang Chang, recorded on merge commit `38b61ea31db100537715bcfebd34bc7b485ae768` with EggTea as Git co-author. [PR #4824](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4824) | Schoenfeld's explicit bound on Chebyshev's `ψ` under RH. |
| [`ZetaTruncatedExplicitPsi`](../Proof/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean) | `lean/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean` | Severin189, recorded on merge commit `5c7305787e93bfca2ad446e8c4b116d59686f24e`. [PR #4956](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4956) | A truncated explicit formula and error estimates for `ψ`. |

## Upstream projects credited in the platform sources

| Platform files | Earlier sources and copyright notices |
| --- | --- |
| `RhSchoenfeldPsi.lean` and `ZetaTruncatedExplicitPsi.lean` | Andrew V. Sutherland's Schoenfeld formalization (revision `0e52d7b1`), analytic preliminaries from Prime Number Theorem And (revision `a4fb6989`), and the zero-symmetry argument from RHPrimeError (revision `c55887da`). The headers preserve the copyright notices of Andrew V. Sutherland (2026), James Sundstrom (2024), Stefan Kebekus (2025) and Matteo Cipollina (2026). [Schoenfeld formalization](https://github.com/AndrewVSutherland/schoenfeld-rh-lean) · [Prime Number Theorem And](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) · [Schoenfeld source header](../Proof/Conjectures/Goldbach/RhSchoenfeldPsi.lean) · [Truncated formula source header](../Proof/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean) |
| `GmDirichletZeroCount.lean` | The high-height argument credits H. A. Helfgott's RSBounds at `82d7a55f02e52cd071cd8ed800cc889a23ad3e61`, through `senamakel/schoenfeld-rh` at `0d24a0c5eac14301655ed2c65163404560e07892`. The file's acknowledgements name OpenAI, Terence Tao, Yury Kudryashov, Stefan Kebekus, Anthropic, Gershon Bialer and the IEANTN contributors. The Ternary Goldbach material preserves its attribution to Charlie Reams and Harald Helfgott and its MIT permission notice. It also credits the Apache-2.0 Prime Number Theorem And material in its Mertens preliminaries. [Zero-count source acknowledgements](../Proof/Conjectures/Goldbach/GmDirichletZeroCount.lean#L113) · [RSBounds revision](https://github.com/Garald1/RSBounds/tree/82d7a55f02e52cd071cd8ed800cc889a23ad3e61) · [Vendored notices](https://github.com/senamakel/schoenfeld-rh/tree/0d24a0c5eac14301655ed2c65163404560e07892/Vendor/Rosser/licenses) · [Ternary Goldbach](https://github.com/calr3/ternary-goldbach) |

The zero-count source also credits Goldbach Proofs PR #5097 for the high-height argument and PR #4914 for the main-term and critical-strip assembly. Both contributions are recorded in Git under Severin189. [PR #5097](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/5097) · [PR #4914](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4914) · [Source acknowledgement](../Proof/Conjectures/Goldbach/GmDirichletZeroCount.lean#L105)

Mathlib and its transitive dependencies are separately licensed packages with pinned revisions. [Lake dependency lock](../lake-manifest.json)

## Analytic adaptations in the upstream project

| Project module | Attribution and changes |
| --- | --- |
| `OnePlusTwoGRH.Release.PrincipalFrozen` | The private reflection lemma `rh_of_zeta_half_plane` adapts the Apache-2.0 `schoenfeldRH_of_halfPlane` from the pinned `RhSchoenfeldPsi.lean`. The platform source credits `RHPrimeError/Converse.lean` at revision `c55887da`. The lemma is renamed, placed in the local namespace, and used in the principal quadratic estimate. The source header preserves the four copyright notices listed above. [Project source](../Proof/OnePlusTwoGRH/Release/PrincipalFrozen.lean) · [Platform source](../Proof/Conjectures/Goldbach/RhSchoenfeldPsi.lean) |

The critical-strip convention also appears in the [GRH statements](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Statements.lean) credited to Levent Alpöge in `lsernau/grh-lean`, copyright 2026 Anthropic, PBC. The [hypothesis used here](../Proof/Chen/GRH/CriticalStrip.lean) is explicit in the [public theorem](../Proof/Second/Statement.lean).
