# Classical SHM Period and Frequency

Lean 4 formalization of the classical simple harmonic motion relations from standard physics textbooks:

\[
T = \frac{2\pi}{\omega}, \qquad \nu = \frac{1}{T} = \frac{\omega}{2\pi}
\]

for the solution \( x(t) = A \cos(\omega t + \varphi) \) with \( \omega > 0 \).

These are direct corollaries of `Real.cos_periodic` in Mathlib.

## Author

Benjamin Stanley Frohman

## License

Apache-2.0

## Build

```
lake build
```

Requires elan + Lean 4.30.0-rc1 toolchain.
