# Pointwise p-adic Approximation of Singular Moduli via G-Functions, Full Orbit Averages, and Sharp Thresholds

Companion paper [v4.0.0](https://doi.org/10.5281/zenodo.25656611) supplies the local CM and truncated mean estimates.

Version 2.0.0, December 28, 2026.

**Sole responsible author** omoriray

[Preprint](paper/main.pdf) | [Submission](paper/tlms-submission.pdf) | [Source](paper/main.tex)

## Results in v2.0.0

- **Pointwise approximation.** For every prime $p \equiv 3 \pmod 4$, including 3, the center $J(-1+ip^k)$ satisfies the logarithmic bound when $k\log p>224000$. The result extends to fixed nonreal Gaussian directions at sufficient scale and to fixed isogenous targets, including isogenies of degree divisible by $p$.
- **Several primes.** A single Pade determinant bounds the minimum normalized depth for independently chosen roots and targets. The explicit height condition uses the sum of the local scales. Its proof controls the sum of the derivative orders needed to recover rank.
- **Full orbits.** The averages include the closest root and hold with one prime fixed throughout each discriminant average. At good primes the effective root-weighted bound is $O_\alpha((\log p)/p+\log^2(2X)/X)$. The paper also gives a first-moment estimate with equal weight per discriminant and a fixed-place main term on the inert layer of conductor prime to $p$.
- **One quadratic field.** The exceptional count is $O(1+\log\log X)$ uniformly in the prime at threshold one and for fixed local data above one half. At good primes on the inert layer of conductor prime to $p$, levels at least $m_0$ admit the uniform threshold $m_0/(2m_0-1)$. Transcendental centers in $\mathbb Q_{13}$ attain the growth order for field discriminant $-7$.

The general pointwise problem and the uniform bound for every discriminant remain open for arbitrary algebraic non-CM centers. Theorem E explains limitations of period elimination, representations by primitives and auxiliary polynomial arguments.

omoriray is the sole responsible author. OpenAI Codex assisted with mathematical development, English drafting and revision, internal proof review and computational verification. Section 1.1 describes the methodology and the limits of the finite checks.

## Reproduce in PowerShell

Use Tectonic 0.17.0, Node.js 22 or later and Python 3.10 or later with assertions enabled. No Python packages are required.

~~~powershell
$env:FONTCONFIG_FILE = (Resolve-Path .github/fonts.conf).Path
tectonic --keep-logs paper/main.tex
tectonic --keep-logs paper/tlms-submission.tex
node scripts/ascii-pdf.mjs
node .github/check.mjs
~~~

The checker reads both TeX logs, compares the PDF page commands and metadata, and runs both Python programs. To run the arithmetic checks separately, keep the scripts together and use

~~~powershell
python -B scripts/verify_gfunction_bounds.py
python -B scripts/verify_averages_and_thresholds.py
~~~

The Fourier and theta computations agree on 180 class polynomials with 953 roots. The threshold grid tests strict inequalities, including ties and reversed depths below the level cutoff. These finite tests do not certify the general proofs.

CI also compares the rebuilt page commands with the committed PDFs. The submission source differs only by commented contact fields for the author.
