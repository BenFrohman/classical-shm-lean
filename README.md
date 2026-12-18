# classical-shm-lean

[![Lean CI](https://github.com/BenFrohman/classical-shm-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/BenFrohman/classical-shm-lean/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

Lean 4 and Mathlib formalization of the classical simple harmonic motion (moto armonico) period and frequency relations. For the motion

$$
x(t) = A \cos(\omega t + \varphi), \qquad \omega > 0,
$$

the period is $T = 2\pi/\omega$ and the frequency is $\nu = 1/T = \omega/(2\pi)$.

## Scope

The development defines the position `shmPosition A ω φ t = A * Real.cos (ω * t + φ)`, the period `shmPeriod ω = 2 * Real.pi / ω`, and the frequency `shmFrequency ω = ω / (2 * Real.pi)`. It proves that the period and the frequency are positive, that each is the reciprocal of the other, that their product is `1`, and that `ω = 2 * π * ν = 2 * π / T`. It proves that `shmPeriod ω` is a period of the motion, including every integer multiple of it, and, when `A ≠ 0`, that every positive period is a positive integer multiple of `shmPeriod ω`, so `shmPeriod ω` is the minimal positive period.

These statements are elementary consequences of the periodicity of the cosine and of the characterization of the solutions of `Real.cos θ = 1`. No physical modelling assumption beyond the given equation of motion is formalized.

## Author

Benjamin Stanley Frohman, ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718).


## Layout

| Path | Purpose |
| --- | --- |
| `ClassicalSHM.lean` | Root module |
| `ClassicalSHM/Basic.lean` | Definitions and theorems |
| `VerifyAxioms.lean` | `#print axioms` audit of every public theorem |
| `.github/workflows/ci.yml` | Build, sorry scan, axiom audit, and kernel check |

## Build

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.30.0-rc1`) with Mathlib `v4.30.0-rc1`.

```
lake exe cache get && lake build
```

## License

Apache License 2.0. See `LICENSE` and `NOTICE`. Copyright (c) 2026 Benjamin Stanley Frohman.
