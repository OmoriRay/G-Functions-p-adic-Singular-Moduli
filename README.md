# Pointwise p-adic Approximation of Singular Moduli via G-Functions, Full Orbit Averages, and Sharp Thresholds

Companion paper [v4.0.0](https://doi.org/10.5281/zenodo.25656611) supplies the local CM and truncated mean estimates.

Version 1.0.0, December 27, 2026.

**Sole responsible author** omoriray

[Preprint](paper/main.pdf) | [Submission](paper/tlms-submission.pdf) | [Source](paper/main.tex)

We prove logarithmic p-adic approximation for an explicit infinite family of non-CM centers and their prime-to-p isogenous targets. We give a simultaneous obstruction, average full orbit sums over discriminants and count exceptional roots in each imaginary quadratic field. The closest root is included. The mean is over discriminants with one prime fixed throughout. The general pointwise and per-discriminant problems remain open.

omoriray is the sole responsible human author. OpenAI Codex assisted with mathematical development, drafting, internal adversarial review, revision and computational checks. Section 1.1 describes the verification and its limits. Finite checks do not certify the general proofs.

## Reproduce in PowerShell

Use Tectonic 0.17.0, Node.js 22 or later and Python 3.10 or later with assertions enabled. No Python packages are required.

~~~powershell
$env:FONTCONFIG_FILE = (Resolve-Path .github/fonts.conf).Path
tectonic --keep-logs paper/main.tex
tectonic --keep-logs paper/tlms-submission.tex
node scripts/ascii-pdf.mjs
node .github/check.mjs
~~~

The checker requires both fresh TeX logs and runs both supplementary programs. Keep the scripts together. They use independent class polynomial algorithms and share test routines. CI additionally compares the rebuilt page commands against the committed PDFs. The journal source reserves commented contact fields for the author.
