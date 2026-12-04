## macOS, 30 passes

| cell | b3a6444 µs | new µs | change (± largest spread) | min paired n | verdict |
|---|---|---|---|---|---|
| 44 keygen | 36.2 | 24.4 | -32.5% (±18.3) | 8 | **real** |
| 44 pk_from_sk | 32.2 | 20.4 | -36.8% (±2.1) | 6 | **real** |
| 44 signing_key | 24.4 | 12.9 | -47.0% (±7.4) | 5 | **real** |
| 44 sign (deterministic) | 142.9 | 131.3 | -8.1% (±1.3) | 7 | **real** |
| 44 sign (hedged) | 136.1 | 124.4 | -8.6% (±14.9) | 5 | not resolved |
| 44 verify | 16.2 | 16.2 | +0.2% (±7.0) | 2 | not resolved |
| 44 verifying_key | 10.0 | 10.0 | +0.3% (±6.9) | 3 | not resolved |
| 44 prepared verify | 6.4 | 6.4 | +0.2% (±1.8) | 2 | not resolved |
| 65 keygen | 75.1 | 55.3 | -26.5% (±25.8) | 9 | **real** |
| 65 pk_from_sk | 55.6 | 35.0 | -37.2% (±38.7) | 6 | not resolved |
| 65 signing_key | 42.8 | 22.4 | -47.6% (±8.3) | 3 | **real** |
| 65 sign (deterministic) | 232.5 | 211.5 | -9.0% (±1.8) | 7 | **real** |
| 65 sign (hedged) | 225.6 | 204.8 | -9.2% (±1.5) | 6 | **real** |
| 65 verify | 24.3 | 24.3 | -0.0% (±7.6) | 4 | not resolved |
| 65 verifying_key | 16.9 | 17.0 | +0.1% (±13.5) | 4 | not resolved |
| 65 prepared verify | 7.7 | 7.6 | -0.3% (±27.4) | 3 | not resolved |
| 87 keygen | 105.2 | 65.1 | -38.1% (±28.1) | 5 | **real** |
| 87 pk_from_sk | 96.9 | 77.9 | -19.6% (±2.5) | 7 | **real** |
| 87 signing_key | 75.6 | 36.9 | -51.1% (±9.4) | 6 | **real** |
| 87 sign (deterministic) | 303.2 | 261.9 | -13.6% (±6.2) | 7 | **real** |
| 87 sign (hedged) | 272.2 | 231.8 | -14.8% (±6.7) | 6 | **real** |
| 87 verify | 39.2 | 39.2 | +0.0% (±12.7) | 4 | not resolved |
| 87 verifying_key | 28.8 | 28.8 | -0.1% (±17.9) | 3 | not resolved |
| 87 prepared verify | 10.4 | 10.4 | +0.2% (±18.8) | 4 | not resolved |

control (largest aws-lc-rs |change|, both binaries, all paddings): 2.5%

(Linux: the invocation filter drops 80 of 1296 invocations)

## Linux, plain

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 94.2 | 89.1 | -5.5..-5.4% (±1.0) | 10 | **real** | 2 / 2 / 2 of 24 |
| 44 pk_from_sk | 72.2 | 53.8 | -25.5..-25.1% (±0.7) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 signing_key | 54.8 | 37.1 | -32.8..-32.3% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 sign (deterministic) | 494.6 | 489.6 | -1.0..-0.9% (±0.6) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 sign (hedged) | 469.5 | 464.5 | -1.1..-1.0% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 verify | 76.3 | 76.4 | +0.1..+0.2% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 verifying_key | 51.1 | 51.0 | -0.2..-0.1% (±0.8) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 prepared verify | 25.3 | 25.3 | -0.1..-0.0% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 65 keygen | 190.8 | 182.7 | -4.3..-4.1% (±0.4) | 11 | **real** | 2 / 2 / 2 of 24 |
| 65 pk_from_sk | 126.7 | 98.8 | -25.2..-22.0% (±1.0) | 10 | **real** | 1 / 1 / 2 of 24 |
| 65 signing_key | 96.1 | 65.2 | -32.2..-27.1% (±2.5) | 10 | **real** | 1 / 1 / 2 of 24 |
| 65 sign (deterministic) | 793.2 | 787.4 | -0.8..-0.7% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 sign (hedged) | 768.6 | 762.8 | -0.9..-0.8% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 verify | 114.8 | 114.9 | -0.1..+0.0% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 verifying_key | 82.8 | 82.8 | -0.0% (±0.5) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 prepared verify | 32.9 | 32.8 | -0.1..-0.0% (±0.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 keygen | 263.0 | 242.4 | -7.8..-7.8% (±0.9) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 pk_from_sk | 216.2 | 153.0 | -29.2..-25.3% (±0.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 167.5 | 104.7 | -42.1..-32.8% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 982.3 | 962.0 | -2.1..-1.9% (±0.5) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 sign (hedged) | 875.3 | 855.0 | -2.3..-2.1% (±0.5) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 verify | 187.9 | 187.9 | -0.0..+0.0% (±0.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 verifying_key | 144.5 | 144.5 | -0.0..+0.1% (±0.9) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 prepared verify | 44.5 | 44.5 | -0.1..+0.0% (±0.3) | 11 | not resolved | 2 / 2 / 2 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 1.6%

## Linux, nc

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 67.7 | 51.5 | -24.0% (±0.4) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 pk_from_sk | 58.9 | 42.6 | -28.0..-27.6% (±1.1) | 12 | **real** | 0 / 0 / 0 of 24 |
| 44 signing_key | 47.6 | 32.0 | -32.9..-32.8% (±0.7) | 12 | **real** | 0 / 0 / 0 of 24 |
| 44 sign (deterministic) | 260.4 | 242.0 | -7.1..-6.6% (±0.9) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 sign (hedged) | 248.1 | 230.0 | -7.3..-7.1% (±1.0) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 verify | 38.5 | 38.6 | -0.1..+0.1% (±0.7) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 44 verifying_key | 26.6 | 26.6 | +0.1..+0.3% (±1.5) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 44 prepared verify | 12.0 | 12.0 | -0.2..-0.0% (±1.0) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 65 keygen | 145.5 | 115.4 | -20.9..-20.7% (±0.5) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 pk_from_sk | 102.3 | 74.9 | -27.5..-26.8% (±0.6) | 9 | **real** | 3 / 2 / 3 of 24 |
| 65 signing_key | 84.1 | 57.7 | -32.0..-31.4% (±2.1) | 9 | **real** | 3 / 2 / 3 of 24 |
| 65 sign (deterministic) | 413.2 | 383.7 | -7.1..-6.9% (±1.9) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 sign (hedged) | 401.4 | 372.1 | -7.3..-7.1% (±0.7) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 verify | 57.6 | 57.8 | +0.2..+0.4% (±1.0) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 65 verifying_key | 43.8 | 43.9 | +0.1..+0.2% (±1.5) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 65 prepared verify | 14.4 | 14.4 | -0.1..+0.3% (±0.9) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 87 keygen | 191.6 | 133.4 | -30.4..-29.8% (±0.7) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 pk_from_sk | 177.7 | 118.2 | -34.2..-33.5% (±0.5) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 188.9 | 91.8 | -51.4..-39.1% (±6.3) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 522.0 | 463.8 | -11.3..-11.2% (±0.5) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 sign (hedged) | 472.3 | 414.4 | -12.6..-12.2% (±0.6) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 verify | 94.9 | 94.9 | -0.0..+0.1% (±0.5) | 9 | not resolved | 3 / 2 / 3 of 24 |
| 87 verifying_key | 76.0 | 76.1 | +0.1..+0.3% (±1.9) | 9 | not resolved | 3 / 2 / 3 of 24 |
| 87 prepared verify | 19.7 | 19.7 | -0.3..+0.3% (±1.0) | 9 | not resolved | 3 / 2 / 3 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 0.8%

## Linux, avx2

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 63.8 | 39.3 | -38.5..-38.1% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 pk_from_sk | 53.6 | 34.3 | -43.9..-36.1% (±1.4) | 9 | **real** | 3 / 2 / 2 of 24 |
| 44 signing_key | 44.8 | 21.3 | -53.0..-52.5% (±0.9) | 9 | **real** | 3 / 2 / 2 of 24 |
| 44 sign (deterministic) | 223.5 | 198.5 | -11.6..-11.2% (±1.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 sign (hedged) | 211.5 | 188.4 | -11.1..-10.9% (±1.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 verify | 25.5 | 25.4 | -0.4..+0.1% (±0.9) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 44 verifying_key | 16.4 | 16.4 | -0.4..-0.2% (±2.1) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 44 prepared verify | 9.4 | 9.4 | -0.2..+0.1% (±1.3) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 65 keygen | 139.2 | 93.6 | -32.8..-32.7% (±0.9) | 10 | **real** | 1 / 0 / 0 of 24 |
| 65 pk_from_sk | 93.4 | 51.7 | -44.6..-44.4% (±2.3) | 11 | **real** | 1 / 1 / 0 of 24 |
| 65 signing_key | 79.4 | 37.8 | -52.5..-51.6% (±0.5) | 11 | **real** | 1 / 1 / 0 of 24 |
| 65 sign (deterministic) | 357.7 | 311.1 | -13.5..-13.0% (±1.0) | 11 | **real** | 1 / 0 / 0 of 24 |
| 65 sign (hedged) | 348.1 | 301.3 | -13.9..-13.4% (±0.9) | 11 | **real** | 1 / 0 / 0 of 24 |
| 65 verify | 37.9 | 38.0 | -0.1..+0.1% (±1.0) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 65 verifying_key | 27.9 | 27.8 | -0.3..-0.0% (±2.0) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 65 prepared verify | 10.8 | 10.9 | -0.3..+0.3% (±1.4) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 87 keygen | 181.1 | 97.5 | -46.8..-46.2% (±0.5) | 10 | **real** | 2 / 2 / 2 of 24 |
| 87 pk_from_sk | 162.9 | 78.9 | -52.2..-51.6% (±1.3) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 150.6 | 60.2 | -60.0..-58.2% (±1.5) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 445.6 | 359.1 | -20.2..-19.4% (±1.1) | 10 | **real** | 2 / 2 / 2 of 24 |
| 87 sign (hedged) | 404.5 | 319.4 | -21.1..-20.9% (±0.9) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 verify | 60.1 | 60.1 | -0.1..+0.0% (±0.6) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 87 verifying_key | 46.4 | 46.3 | -0.2..+0.1% (±3.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 prepared verify | 14.5 | 14.5 | -0.1..+0.3% (±1.9) | 11 | not resolved | 2 / 2 / 2 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 0.5%
