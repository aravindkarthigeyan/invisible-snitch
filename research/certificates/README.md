# Reproducing the arithmetic certificates

Run from this directory with Python 3.12 and a Rust compiler supporting edition 2021 and integer square roots. No third-party packages or crates are needed. Python assertions and Rust overflow checks must be enabled. Each program should terminate successfully. A failed assertion or a nonzero exit code invalidates that check.

## Python

```sh
python -B half.py
python -B half16.py
python -B sweep16.py
python -B reversal17.py
python -B dual19.py
python -B support21.py
python -B prices23.py
python -B price25.py
python -B price27.py
python -B price31.py
```

| Files | What the calculation checks |
|---|---|
| [half.py](half.py), [half16.py](half16.py), [sweep16.py](sweep16.py) | Enclosures for the [first](../08b-arc.md) and [improved](../16b-arc.md) half-speed constructions |
| [reversal17.py](reversal17.py), [dual19.py](dual19.py) | [Range reversals](../17-lower.md) and [two-point inequalities](../19-lower.md) |
| [support21.py](support21.py) | The support estimates for the [half-speed lower bound](../21-lower.md) |
| [prices23.py](prices23.py), [price25.py](price25.py), [price27.py](price27.py), [price31.py](price31.py) | Successive constants for the [high-speed lower bound](../31-lower.md) |

## Rust

```sh
rustc --edition=2021 -O -C overflow-checks=yes turn23.rs -o turn23
./turn23
rustc --edition=2021 -O -C overflow-checks=yes turn27.rs -o turn27
./turn27
```

On Windows use the .exe suffix for the output and executable names. [turn23.rs](turn23.rs) checks 99,692 interval boxes and [turn27.rs](turn27.rs) checks 1,263,138. See the [reduction to scalar inequalities](../23b-certificate.md) and [the refined estimates](../27-lower.md). Each program checks its own embedded data.

The certificates address inequalities used by the proofs. They do not certify the derivation of those inequalities or simulate a pursuit.
