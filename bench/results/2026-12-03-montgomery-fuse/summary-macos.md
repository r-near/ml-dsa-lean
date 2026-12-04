# macOS aarch64: runs 1 to 3

#### mac: old-mac (A) vs new-mac (B), microseconds; control 0.7%; clean cells old-mac 55/180, new-mac 57/180

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | verify | ours | 16.32 | 16.12 | -1.2% | -1.6% .. -0.6% (2) | 4.9% | ~ |
| 44 | verifying_key | ours | 9.95 | 9.92 | -0.3% | +0.1% .. +1.4% (2) | 6.4% | ~ |
| 44 | prepared verify | ours | 6.57 | 6.38 | -2.9% | -3.1% .. -2.4% (4) | 0.7% | faster |
| 44 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | verify | aws-lc-rs | 11.38 | 11.36 | -0.3% | -0.4% .. -0.0% (3) | 0.4% | ~ |
| 65 | verify | ours | 24.48 | 24.24 | -1.0% | -1.5% .. -0.6% (3) | 0.8% | faster |
| 65 | verifying_key | ours | 16.83 | 16.84 | +0.1% | -0.2% .. +0.0% (2) | 6.2% | ~ |
| 65 | prepared verify | ours | 7.91 | 7.63 | -3.6% | -3.5% .. -2.8% (3) | 0.9% | faster |
| 65 | keygen | aws-lc-rs | 21.53 | 21.49 | -0.2% | -0.6% .. +0.0% (3) | 7.0% | ~ |
| 65 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | verify | ours | 39.46 | 39.03 | -1.1% | -2.8% .. -1.3% (2) | 3.9% | ~ |
| 87 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 87 | prepared verify | ours | 10.69 | 10.38 | -3.0% | -4.0% .. -2.8% (2) | 0.8% | ~ |
| 87 | keygen | aws-lc-rs | 33.33 | 33.56 | +0.7% | -0.2% .. +0.2% (2) | 6.7% | ~ |
| 87 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |

#### mac2: old-mac (A) vs new-mac (B), microseconds; control 0.6%; clean cells old-mac 97/300, new-mac 90/300

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | verify | ours | 16.41 | 16.11 | -1.8% | -2.8% .. -0.7% (2) | 4.3% | ~ |
| 44 | verifying_key | ours | 9.91 | 9.91 | -0.0% | -1.3% .. +0.4% (4) | 1.2% | ~ |
| 44 | prepared verify | ours | 6.59 | 6.39 | -3.0% | -4.3% .. -2.5% (4) | 9.0% | ~ |
| 44 | keygen | aws-lc-rs | 11.93 | 11.94 | +0.1% | -2.4% .. +0.5% (4) | 7.1% | ~ |
| 44 | verify | aws-lc-rs | 11.42 | 11.34 | -0.6% | -1.4% .. -1.4% (1) | 1.8% | ~ |
| 65 | verify | ours | 24.41 | 24.31 | -0.4% | -2.0% .. -0.3% (4) | 1.7% | ~ |
| 65 | verifying_key | ours | 16.82 | 16.84 | +0.1% | -0.3% .. +1.0% (4) | 9.9% | ~ |
| 65 | prepared verify | ours | 7.93 | 7.63 | -3.7% | -6.3% .. -3.7% (4) | 4.1% | ~ |
| 65 | keygen | aws-lc-rs | 21.54 | 21.50 | -0.2% | -1.1% .. +0.3% (5) | 7.7% | ~ |
| 65 | verify | aws-lc-rs | 19.16 | 19.17 | +0.1% | -1.6% .. -0.1% (3) | 3.8% | ~ |
| 87 | verify | ours | 39.34 | 39.02 | -0.8% | -0.8% .. +0.6% (2) | 2.0% | ~ |
| 87 | verifying_key | ours | 28.64 | 28.74 | +0.3% | -0.1% .. +1.6% (2) | 7.6% | ~ |
| 87 | prepared verify | ours | 10.71 | 10.40 | -2.9% | -3.6% .. -1.6% (3) | 2.8% | faster |
| 87 | keygen | aws-lc-rs | 33.47 | 33.50 | +0.1% | +0.0% .. +0.9% (2) | 7.2% | ~ |
| 87 | verify | aws-lc-rs | 31.20 | 31.19 | -0.0% | -0.1% .. +2.2% (2) | 21.8% | ~ |

#### mac3: old-mac (A) vs new-mac (B), microseconds; control 0.2%; clean cells old-mac 149/240, new-mac 158/240

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | verify | ours | 16.25 | 16.08 | -1.0% | -2.3% .. -0.1% (7) | 1.5% | ~ |
| 44 | verifying_key | ours | 9.88 | 9.86 | -0.1% | -1.2% .. +0.1% (10) | 1.4% | ~ |
| 44 | prepared verify | ours | 6.55 | 6.36 | -3.0% | -3.2% .. -2.0% (7) | 1.8% | faster |
| 44 | keygen | aws-lc-rs | 11.85 | 11.88 | +0.2% | -0.1% .. +1.1% (5) | 7.0% | ~ |
| 44 | verify | aws-lc-rs | 11.31 | 11.30 | -0.1% | -0.5% .. +0.1% (6) | 1.0% | ~ |
| 65 | verify | ours | 24.37 | 24.05 | -1.3% | -1.4% .. -1.0% (5) | 1.1% | faster |
| 65 | verifying_key | ours | 16.74 | 16.76 | +0.1% | -0.3% .. +1.1% (5) | 1.7% | ~ |
| 65 | prepared verify | ours | 7.88 | 7.58 | -3.7% | -5.0% .. -3.0% (8) | 1.6% | faster |
| 65 | keygen | aws-lc-rs | 21.41 | 21.36 | -0.2% | -0.5% .. -0.1% (7) | 0.9% | ~ |
| 65 | verify | aws-lc-rs | 19.06 | 19.04 | -0.1% | -1.2% .. -0.0% (6) | 1.1% | ~ |
| 87 | verify | ours | 39.16 | 38.81 | -0.9% | -1.9% .. +0.8% (10) | 2.2% | ~ |
| 87 | verifying_key | ours | 28.49 | 28.55 | +0.2% | -0.5% .. +1.4% (8) | 1.7% | ~ |
| 87 | prepared verify | ours | 10.66 | 10.29 | -3.4% | -4.9% .. -1.9% (7) | 2.7% | faster |
| 87 | keygen | aws-lc-rs | 33.18 | 33.21 | +0.1% | -0.3% .. +1.8% (10) | 2.0% | ~ |
| 87 | verify | aws-lc-rs | 31.00 | 31.07 | +0.2% | -1.9% .. +1.8% (7) | 2.2% | ~ |
