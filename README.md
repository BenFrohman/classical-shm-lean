# Classical Simple Harmonic Motion Period and Frequency in Lean 4

Formalization of the standard textbook relations for classical SHM:

\[
T = \frac{2\pi}{\omega}, \qquad \nu = \frac{1}{T} = \frac{\omega}{2\pi}
\]

for the solution \( x(t) = A \cos(\omega t + \varphi) \) with \( \omega > 0 \).

These are direct corollaries of the 2π-periodicity of `Real.cos` in Mathlib.

Author: Benjamin Stanley Frohman

## Build

```bash
elan override set leanprover/lean4:stable
lake build
```

Apache-2.0 licensed.
