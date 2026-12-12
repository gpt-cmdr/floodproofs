# SWMM findings on the current engines

Generated 2026-12-09T04:38:56+00:00.

`present`: the defect still shows. `absent`: it does not (fixed, or the check no longer applies). Engine checks are runs of compiled code; the `xsect-lean` rows are Bob Dickinson's Lean 4 theorems re-checked by the Lean kernel against each engine's own `xsect.dat`.

| Finding | epa-develop `07c371f8` legacy | epa-release `7952ca83` legacy | hc-swmm6_rel `03becde2` v6 | hc-swmm6_rel `03becde2` legacy | hc-develop `8dd7387c` v6 | hc-develop `8dd7387c` legacy | hc-pr244 `de9c9d62` v6 | hc-pr244 `de9c9d62` legacy | hc-release `86c28a88` v6 | hc-release `86c28a88` legacy | owa-develop `6c812015` legacy | hc-pr245 `f5c0269a` v6 | hc-pr245 `f5c0269a` legacy |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **OS-F1** Pressurised SLOT Picard iteration stops converging above a computable step (dt * lambda_max < 18) | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **OS-F2** VARIABLE_STEP controller ignores surcharged links and nodes | present | present | present | present | present | present | present | present | present | present | present | absent | absent |
| **OS-F3** Hitting MAX_TRIALS is silent and changes mass balance | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **OS-F4** Downstream node surface area jumps with depth (fasnh slope reversed) | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **OS-F5** Partly submerged side orifice passes less flow as head rises past the crown | present | present | present | present | present | present | absent | absent | present | present | present | present | present |
| **OS-F6** SLOT flow area decreases with depth between about 1.29 D and 1.78 D | present | present | absent | absent | present | present | absent | absent | present | present | present | absent | absent |
| **OS-F7** Initial conduit storage booked at normal depth when initial flow is non-zero | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **OS-F7b** Slot storage is never booked at t=0, so a steady surcharged network reports a storage gain and a negative continuity error | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **OS-B1** swmm_open calls realpath() into a MAXFNAME+1 buffer: every run aborts on glibc builds with _FORTIFY_SOURCE | present | present | absent | absent | absent | absent | absent | absent | absent | absent | present | absent | absent |
| **DX-1** Egg-shaped section factor is not monotone near empty (Dickinson finding 1) | present | present | absent | absent | present | present | absent | absent | present | present | present | absent | absent |
| **DX-1 probe** compiled-engine probe (Dickinson's engine/probe.c, legacy C sources) | present | present | absent | absent | present | present | absent | absent | present | present | present | absent | absent |
| **DX-2** Rect-triangular section accepts a triangle taller than the section, with aFull too small (Dickinson finding 2) | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **DX-2 probe** compiled-engine probe (Dickinson's engine/probe.c, legacy C sources) | present | present | present | present | present | present | present | present | present | present | present | present | present |
| **DX-3** invLookup() peak assumption and sMax constants vs the section-factor tables (Dickinson finding 3) | present | present | absent | absent | present | present | absent | absent | present | present | present | absent | absent |

## Details

### epa-develop @ `07c371f8a0` (refs/heads/develop)
- Lean re-check: tables identical to the ones Dickinson proved against; 78/78 theorems check.
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 83.7% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.2% not converging, dt<=60 trials 200: 99.7% not converging
- legacy OS-F3: continuity at dt 24 s: +1.868% with 8 trials, +0.397% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -1.169% with InitFlow 0, -59.650% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/solver/dwflow.c:367
- OS-F6: pattern found at src/solver/dwflow.c:617
- OS-B1: pattern found at src/solver/swmm5.c:1593
- DX-1 probe: compiled getSofA falls from 0.000601 to 1.92e-12 between A/Afull 0.0040755735 and 0.0040755736
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: all of Dickinson's theorems for this finding check against this engine's tables
- DX-3: all of Dickinson's theorems for this finding check against this engine's tables

### epa-release @ `7952ca8379` (refs/tags/v5.2.4)
- Lean re-check: tables identical to the ones Dickinson proved against; 78/78 theorems check.
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 83.7% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.2% not converging, dt<=60 trials 200: 99.7% not converging
- legacy OS-F3: continuity at dt 24 s: +1.868% with 8 trials, +0.397% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -1.169% with InitFlow 0, -59.650% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/solver/dwflow.c:367
- OS-F6: pattern found at src/solver/dwflow.c:617
- OS-B1: pattern found at src/solver/swmm5.c:1593
- DX-1 probe: compiled getSofA falls from 0.000601 to 1.92e-12 between A/Afull 0.0040755735 and 0.0040755736
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: all of Dickinson's theorems for this finding check against this engine's tables
- DX-3: all of Dickinson's theorems for this finding check against this engine's tables

### hc-swmm6_rel @ `03becde277` (refs/heads/swmm6_rel)
- Lean re-check: tables different from the ones Dickinson proved against; 65/78 theorems check: failing `S_BasketHandle_peak`, `S_Catenary_flat_top`, `S_Catenary_no_strict_peak`, `S_Egg_peak`, `S_Gothic_peak`, `S_Horseshoe_peak`, `S_SemiCirc_peak`, `egg_getSofA_jump`, `egg_getSofA_not_monotone`, `lowEnd_S_Egg_fails`, `not_lowEnd_S_Egg`, `sMax_egg_low`, `sMax_equal`
- v6 OS-F1: non-convergence onset at fixed dt = 23.0 s
- v6 OS-F2: variable step: dt<=30 trials 8: 88.0% not converging, dt<=60 trials 8: 97.7% not converging, dt<=30 trials 200: 55.8% not converging, dt<=60 trials 200: 68.1% not converging
- v6 OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- v6 OS-F5: head up, flow down
- v6 DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- v6 OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- v6 OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 88.0% not converging, dt<=60 trials 8: 97.7% not converging, dt<=30 trials 200: 55.8% not converging, dt<=60 trials 200: 68.1% not converging
- legacy OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/legacy/engine/dwflow.c:480, src/engine/hydraulics/DynamicWave.cpp:2380
- OS-F6: pattern absent from src/legacy/engine/dwflow.c, src/engine/hydraulics/DynamicWave.cpp
- OS-B1: pattern absent from src/legacy/engine/swmm5.c
- DX-1 probe: compiled getSofA increases over all 9 probe points
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: no longer checks: lowEnd_S_Egg_fails, egg_getSofA_jump, egg_getSofA_not_monotone
- DX-3: no longer checks: S_Catenary_no_strict_peak, sMax_egg_low

### hc-develop @ `8dd7387c0c` (refs/heads/develop)
- Lean re-check: tables identical to the ones Dickinson proved against; 78/78 theorems check.
- v6 OS-F1: non-convergence onset at fixed dt = 23.0 s
- v6 OS-F2: variable step: dt<=30 trials 8: 85.3% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.7% not converging, dt<=60 trials 200: 99.7% not converging
- v6 OS-F3: continuity at dt 24 s: +4.084% with 8 trials, +0.881% with 200
- v6 OS-F5: head up, flow down
- v6 DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- v6 OS-F7: routing continuity -1.169% with InitFlow 0, -59.648% with InitFlow 0.02 m3/s
- v6 OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 83.7% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.2% not converging, dt<=60 trials 200: 99.7% not converging
- legacy OS-F3: continuity at dt 24 s: +1.868% with 8 trials, +0.397% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -1.169% with InitFlow 0, -59.650% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/legacy/engine/dwflow.c:423, src/engine/hydraulics/DynamicWave.cpp:1718
- OS-F6: pattern found at src/legacy/engine/dwflow.c:673, src/engine/hydraulics/DynamicWave.cpp:146
- OS-B1: pattern absent from src/legacy/engine/swmm5.c
- DX-1 probe: compiled getSofA falls from 0.000601 to 1.92e-12 between A/Afull 0.0040755735 and 0.0040755736
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: all of Dickinson's theorems for this finding check against this engine's tables
- DX-3: all of Dickinson's theorems for this finding check against this engine's tables

### hc-pr244 @ `de9c9d6258` (refs/pull/244/head)
- Lean re-check: tables different from the ones Dickinson proved against; 65/78 theorems check: failing `S_BasketHandle_peak`, `S_Catenary_flat_top`, `S_Catenary_no_strict_peak`, `S_Egg_peak`, `S_Gothic_peak`, `S_Horseshoe_peak`, `S_SemiCirc_peak`, `egg_getSofA_jump`, `egg_getSofA_not_monotone`, `lowEnd_S_Egg_fails`, `not_lowEnd_S_Egg`, `sMax_egg_low`, `sMax_equal`
- v6 OS-F1: non-convergence onset at fixed dt = 23.0 s
- v6 OS-F2: variable step: dt<=30 trials 8: 88.0% not converging, dt<=60 trials 8: 97.7% not converging, dt<=30 trials 200: 55.8% not converging, dt<=60 trials 200: 68.1% not converging
- v6 OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- v6 OS-F5: monotone
- v6 DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- v6 OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- v6 OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 88.0% not converging, dt<=60 trials 8: 97.7% not converging, dt<=30 trials 200: 55.8% not converging, dt<=60 trials 200: 68.1% not converging
- legacy OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- legacy OS-F5: monotone
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/legacy/engine/dwflow.c:480, src/engine/hydraulics/DynamicWave.cpp:2380
- OS-F6: pattern absent from src/legacy/engine/dwflow.c, src/engine/hydraulics/DynamicWave.cpp
- OS-B1: pattern absent from src/legacy/engine/swmm5.c
- DX-1 probe: compiled getSofA increases over all 9 probe points
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: no longer checks: lowEnd_S_Egg_fails, egg_getSofA_jump, egg_getSofA_not_monotone
- DX-3: no longer checks: S_Catenary_no_strict_peak, sMax_egg_low

### hc-release @ `86c28a886e` (refs/tags/v6.0.0-alpha.3)
- Lean re-check: tables identical to the ones Dickinson proved against; 78/78 theorems check.
- v6 OS-F1: non-convergence onset at fixed dt = 23.0 s
- v6 OS-F2: variable step: dt<=30 trials 8: 85.3% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.7% not converging, dt<=60 trials 200: 99.7% not converging
- v6 OS-F3: continuity at dt 24 s: +4.084% with 8 trials, +0.881% with 200
- v6 OS-F5: head up, flow down
- v6 DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- v6 OS-F7: routing continuity -1.169% with InitFlow 0, -59.648% with InitFlow 0.02 m3/s
- v6 OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 83.7% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.2% not converging, dt<=60 trials 200: 99.7% not converging
- legacy OS-F3: continuity at dt 24 s: +1.868% with 8 trials, +0.397% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -1.169% with InitFlow 0, -59.650% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/legacy/engine/dwflow.c:423, src/engine/hydraulics/DynamicWave.cpp:1718
- OS-F6: pattern found at src/legacy/engine/dwflow.c:673, src/engine/hydraulics/DynamicWave.cpp:146
- OS-B1: pattern absent from src/legacy/engine/swmm5.c
- DX-1 probe: compiled getSofA falls from 0.000601 to 1.92e-12 between A/Afull 0.0040755735 and 0.0040755736
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: all of Dickinson's theorems for this finding check against this engine's tables
- DX-3: all of Dickinson's theorems for this finding check against this engine's tables

### owa-develop @ `6c81201589` (refs/heads/develop)
- Lean re-check: tables identical to the ones Dickinson proved against; 78/78 theorems check.
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 83.7% not converging, dt<=60 trials 8: 99.7% not converging, dt<=30 trials 200: 68.2% not converging, dt<=60 trials 200: 99.7% not converging
- legacy OS-F3: continuity at dt 24 s: +1.868% with 8 trials, +0.397% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -1.169% with InitFlow 0, -59.650% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.386 (+0.030) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/solver/dwflow.c:367
- OS-F6: pattern found at src/solver/dwflow.c:617
- OS-B1: pattern found at src/solver/swmm5.c:1647
- DX-1 probe: compiled getSofA falls from 0.000601 to 1.92e-12 between A/Afull 0.0040755735 and 0.0040755736
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: all of Dickinson's theorems for this finding check against this engine's tables
- DX-3: all of Dickinson's theorems for this finding check against this engine's tables

### hc-pr245 @ `f5c0269a86` (refs/pull/245/head)
- Lean re-check: tables different from the ones Dickinson proved against; 65/78 theorems check: failing `S_BasketHandle_peak`, `S_Catenary_flat_top`, `S_Catenary_no_strict_peak`, `S_Egg_peak`, `S_Gothic_peak`, `S_Horseshoe_peak`, `S_SemiCirc_peak`, `egg_getSofA_jump`, `egg_getSofA_not_monotone`, `lowEnd_S_Egg_fails`, `not_lowEnd_S_Egg`, `sMax_egg_low`, `sMax_equal`
- v6 OS-F1: non-convergence onset at fixed dt = 23.0 s
- v6 OS-F2: variable step: dt<=30 trials 8: 0.1% not converging, dt<=60 trials 8: 0.1% not converging, dt<=30 trials 200: 0.0% not converging, dt<=60 trials 200: 0.0% not converging
- v6 OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- v6 OS-F5: head up, flow down
- v6 DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- v6 OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- v6 OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- legacy OS-F1: non-convergence onset at fixed dt = 23.0 s
- legacy OS-F2: variable step: dt<=30 trials 8: 0.1% not converging, dt<=60 trials 8: 0.1% not converging, dt<=30 trials 200: 0.0% not converging, dt<=60 trials 200: 0.0% not converging
- legacy OS-F3: continuity at dt 24 s: +21.329% with 8 trials, +0.061% with 200
- legacy OS-F5: head up, flow down
- legacy DX-2: accepted; Full Area 0.50 ft2 (0.67 ft2 is the area the engine computes at full depth)
- legacy OS-F7: routing continuity -7.123% with InitFlow 0, -69.046% with InitFlow 0.02 m3/s
- legacy OS-F7b: initial stored 2.356, final 2.539 (+0.183) with inflow 0.210 = outflow 0.210 (report volume units)
- OS-F4: pattern found at src/legacy/engine/dwflow.c:480, src/engine/hydraulics/DynamicWave.cpp:2384
- OS-F6: pattern absent from src/legacy/engine/dwflow.c, src/engine/hydraulics/DynamicWave.cpp
- OS-B1: pattern absent from src/legacy/engine/swmm5.c
- DX-1 probe: compiled getSofA increases over all 9 probe points
- DX-2 probe: setParams accepts the section; aFull 0.5000, getAofY(yFull) 0.6667
- DX-1: no longer checks: lowEnd_S_Egg_fails, egg_getSofA_jump, egg_getSofA_not_monotone
- DX-3: no longer checks: S_Catenary_no_strict_peak, sMax_egg_low
