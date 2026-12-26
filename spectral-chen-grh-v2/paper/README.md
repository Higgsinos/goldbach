# Manuscripts

**Zhe Wei** · [Theorem](../Proof/Second/Statement.lean) · [Equations and declarations](../verification/equations.md) · [Proof map](../PROOF_MAP.md)

| Edition | PDF | TeX entry | Pages |
|---|---|---|---:|
| English, full | [characters.pdf](characters.pdf) | [characters.tex](characters.tex) | 127 |
| English, concise | [concise.pdf](concise.pdf) | [concise.tex](concise.tex) | 34 |
| 中文详本 | [characters-zh.pdf](characters-zh.pdf) | [characters-zh.tex](characters-zh.tex) | 110 |
| 中文简本 | [concise-zh.pdf](concise-zh.pdf) | [concise-zh.tex](concise-zh.tex) | 31 |

The four manuscripts share a theorem, proof diagram and notation. The concise editions develop the operator comparison and its arithmetic consequences. The longer editions derive the analytic bounds and directed comparisons in detail. For a particular displayed formula, the [index](../verification/equations.md) gives the printed number and page in each edition, the TeX source and the corresponding Lean source.

## Typesetting

From this directory use a Unicode TeX engine with the standard mathematical packages, `fontspec` and TikZ. The Chinese editions also use `ctex` with the Fandol fonts. All bibliography entries and graphics are in the source. Each entry can be compiled independently.

```sh
tectonic characters.tex
tectonic concise.tex
tectonic characters-zh.tex
tectonic concise-zh.tex
```

With a full TeX Live installation one can instead run `latexmk -xelatex characters.tex`, and analogously for the other entries. A separate output directory keeps the source tree free of auxiliary files. The English full article was compiled with XeLaTeX (TeX Live 2025). The other three PDFs were compiled with Tectonic. The page numbers refer to these PDFs.

## Source structure

- [`layout.tex`](layout.tex) sets the notation, type and page geometry.
- [`route.tex`](route.tex) draws the dependency diagram. [`references.tex`](references.tex) contains the bibliography and acknowledgment.
- [`en/`](en/) and [`zh/`](zh/) contain the chapters. Each `brief/` directory supplies the shorter tensor, reflection, lower-range and final comparison sections. Other chapters use the edition switch in the entry file.
- For a source submission select one entry file and its `\input` files, keeping the named subdirectories. The entry file can be renamed `main.tex`. The other entry files, generated PDFs and Lean project are unnecessary for typesetting.

## Single-manuscript source

For the full English article, select `characters.tex`, `layout.tex`, `route.tex`, `references.tex` and the files immediately inside `en/`. The entries inside `en/brief/` belong only to the shorter article. To expose the document class in the root source, replace `\input{layout}` with the preamble from `layout.tex` using the 11-point class and omit the separate layout file. With this entry named `main.tex`, the [arXiv compilation settings](https://info.arxiv.org/help/00README.html) can be recorded in `00README.json`.

```json
{
  "spec_version": 1,
  "process": {"compiler": "xelatex"},
  "sources": [{"filename": "main.tex", "usage": "toplevel"}]
}
```

## 中文说明

四稿使用相同的定理、示意图和核心符号。详本展开解析估计、有限区间上的有向舍入及无穷段的证明。[公式索引](../verification/equations.md) 将各稿的编号与页码对应到 TeX 及 Lean 源码行。中文排版使用 `ctex` 的 Fandol 字体。每次只需选择一个入口文件并保留其引用文件的相对路径。
