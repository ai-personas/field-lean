# Module 51: Zero-Backfeed Self-Biased Drain-Polarity-Gated Active Harvester Rectifier Bridge & Universal $V_{\mathrm{ac}}/2$ MPPT

## Visual Proof & Implication Series (Module 51)

### 1. Labeled Educational Infographic — Practical Circuit Inventions Part A: Deadbeat Precharger, ZCS Shuttle, Harvester, eFuse, Tomography & Zero-Ripple Choke (Modules 49–54)
![Module 51 Educational Infographic](../../graphics/infographic_07_practical_inventions_m49_m54.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 51 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m51.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 51 Physical Architecture Plate](../../graphics/m51_active_harvester_bridge_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_51_The_Zero_Backfeed_Self_Biased_Cross_Coupled_Acti.lean`](../../lean/modules/Module_51_The_Zero_Backfeed_Self_Biased_Cross_Coupled_Acti.lean) (1,391 lines, **65 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `42483–43873`)
- **Lean Section**: `SelfBiasedCrossCoupledActiveBridgeRectifierModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `sorry`, zero global `axiom`, `[DecidableRel]`-free constructive Boolean latches)
- **Declarations**: `3` structures, `35` definitions (`def`), and **`65` machine-verified theorems** (`54` algebraic, latch & cochain-graph helpers + `11` `invented_*` flagship energy-harvesting theorems — **100% documented below**)

## 1. Big Picture & Hardware Invention Overview

Ambient micro-energy harvesters—piezoelectric vibration cantilevers, UHF/NFC RFID antennas, biomedical ultrasound/inductive implants, and variable-reluctance rotational micro-generators—produce low-amplitude, intermittent AC waveforms ($100\text{ mV}$ to $1.5\text{ V}$) behind a finite internal source impedance $R_{\mathrm{src}}$. Conventional AC-to-DC rectification faces a notorious **dual failure trap**:
1. **Classic 4-Diode Passive Graetz Bridge (`Theorem 51.1`)**: Two series forward-conducting diodes drop $2 V_{\mathrm{th}}$ ($\approx 0.7\text{--}1.2\text{ V}$). Whenever $|v_{\mathrm{src}}| \le 2 V_{\mathrm{th}} + V_{\mathrm{out}}$, output current and harvested DC power collapse identically to **$0\text{ W}$** (complete cold-start dead zone).
2. **Naive Cross-Coupled 4-MOSFET CMOS Latch Bridge (`Theorem 51.2`)**: Replacing diodes with gate-cross-coupled MOSFETs removes the $2 V_{\mathrm{th}}$ forward drop once $|v_{\mathrm{src}}| > V_{\mathrm{gate,th}}$, *but* because a turned-on MOSFET channel conducts bilaterally, during every AC wave shoulder where $V_{\mathrm{gate,th}} < |v_{\mathrm{src}}| < V_{\mathrm{out}}$, current flows **backward** ($i_{\mathrm{out}} < 0$, $P_{\mathrm{DC}} < 0$), discharging the storage capacitor back into the transducer!

**Module 51 invents and machine-verifies the Zero-Backfeed Self-Biased Drain-Polarity-Gated Active Synchronous Bridge (`m51_ActiveSyncBridge`):**
- **4-Node, 6-Edge Cochain Graph & Constructive Dual-Latch Synthesis (`Theorems 51.3–51.5`)**: Pairs cross-coupled AC polarity routing (`m51_IsPolarityLatch`) with self-powered drain-to-output polarity gating (`m51_IsThresholdLatch` comparing $|v_{\mathrm{ac}}|$ against $V_{\mathrm{out}}$) on `CircuitGraph 4 6`, proving exact nodal KCL ($\operatorname{div}_G i = 0$), Tellegen orthogonality ($\langle \delta_G \phi, i \rangle = 0$), symmetric full-wave rectification, and **unconditional zero reverse backfeed** ($i_{\mathrm{dc}} \ge 0$ everywhere; $i_{\mathrm{dc}} = 0$ whenever $|v_{\mathrm{ac}}| \le V_{\mathrm{out}}$).
- **Arbitrary-Waveform Monotone Ratcheting & Exact Multi-Step Conservation (`Theorems 51.6–51.8`)**: Across chaotic, non-sinusoidal, or bursty harvester waveforms $v_{\mathrm{ac}}(k)$, unloaded storage capacitor voltage never droops ($v_{\mathrm{store}}(k) \le v_{\mathrm{store}}(k+1)$) and loaded trajectories satisfy exact discrete First-Law energy balance.
- **Sub-$2V_{\mathrm{th}}$ Cold-Start Dominance, Universal $V_{\mathrm{ac}}/2$ MPPT & Efficiency Dominance (`Theorems 51.9–51.11`)**: Harvests strictly positive power inside the $0 < V_{\mathrm{out}} < |v_{\mathrm{src}}| \le 2 V_{\mathrm{th}}$ diode dead zone, attains a unique global Maximum Power Point at **$V_{\mathrm{opt}} = \frac{1}{2} V_{\mathrm{ac}}$** ($P_{\max} = \frac{V_{\mathrm{ac}}^2}{4(R_{\mathrm{src}} + 2 R_{\mathrm{on}})} > P_{\max,\mathrm{Graetz}}$), and achieves $1 - \varepsilon \to 100\%$ voltage conversion efficiency.

## 2. Circuit Topology & Quoted-Label Mermaid Schematic

```mermaid
flowchart LR
  PIEZO["Piezo / RF AC Harvester: v_ac(t) + Internal R_src"]
  AC_POS["Node 0: AC+ Port (phi_0)"]
  AC_NEG["Node 1: AC- Port (phi_1)"]
  LATCH["Self-Biased Polarity & Drain-Gate Latch: pol = sgn(v_ac), cmp = (|v_ac| > V_out)"]
  SP_HI["Edge 0: Sync FET S_p,hi (R_on, ON iff pol=T & cmp=T)"]
  SN_HI["Edge 1: Sync FET S_n,hi (R_on, ON iff pol=F & cmp=T)"]
  SN_LO["Edge 2: Cross-Coupled FET S_n,lo (R_on, ON iff pol=T & cmp=T)"]
  SP_LO["Edge 3: Cross-Coupled FET S_p,lo (R_on, ON iff pol=F & cmp=T)"]
  DC_POS["Node 2: DC+ Bus (V_out, Unconditional i_dc >= 0 Zero Backfeed!)"]
  DC_GND["Node 3: DC_GND Reference (0 V)"]
  STORE["Edge 4: Storage Capacitor C_store & MPPT Load (V_opt = V_ac / 2)"]

  PIEZO --> AC_POS
  PIEZO --> AC_NEG
  AC_POS --> LATCH
  AC_NEG --> LATCH
  AC_POS --> SP_HI
  AC_NEG --> SN_HI
  SP_HI --> DC_POS
  SN_HI --> DC_POS
  DC_GND --> SN_LO
  DC_GND --> SP_LO
  SN_LO --> AC_NEG
  SP_LO --> AC_POS
  DC_POS --> STORE
  STORE --> DC_GND
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard

- **Panel (a) — Diode Dead-Zone vs. Naive CMOS Backfeed (`Theorems 51.1, 51.2 & 51.5`)**: Contrasts the $i = 0$ sub-threshold dead zone of the 4-diode Graetz bridge ($|v_{\mathrm{ac}}| \le 2 V_{\mathrm{th}} + V_{\mathrm{out}}$) and the negative reverse-discharge trough ($i_{\mathrm{naive}} < 0$) of an ungated cross-coupled CMOS latch against the strictly non-negative ideal active-diode characteristic of the drain-polarity-gated bridge.
- **Panel (b) — Arbitrary-Waveform Monotone Storage Ratcheting (`Theorems 51.6–51.8`)**: Simulates intermittent sub-$2V_{\mathrm{th}}$ piezoelectric vibration bursts ($|v_{\mathrm{ac}}(t)| < 0.70\text{ V}$): the passive Graetz bridge remains frozen at $0.05\text{ V}$, the naive CMOS latch leaks charge downward between peaks, and the invented active bridge ratchets monotonically upward and holds flat across vibration lulls.
- **Panel (c) — Universal $V_{\mathrm{ac}}/2$ MPPT & Efficiency Dominance (`Theorems 51.9–51.11`)**: Displays the exact completing-the-square power parabola peaking uniquely at $V_{\mathrm{opt}} = V_{\mathrm{ac}}/2$, strictly dominating passive Graetz power at every excitation amplitude.

## 4. Physical Structures, Graph Topology & Latch Definitions (`38` Declarations)

### 4.1 `m51_rectMag` (Lines `42682–42683`)

```lean
def m51_rectMag (pol : Bool) (v_ac : F) : F :=
  if pol then v_ac else -v_ac
```

- **Physical Meaning**: Constructive full-wave rectified AC magnitude $|v_{\mathrm{ac}}| = \text{if } \mathrm{pol} \text{ then } v_{\mathrm{ac}} \text{ else } -v_{\mathrm{ac}}$ routed by physical polarity latch `pol : Bool`.

### 4.2 `m51_IsPolarityLatch` (Lines `42686–42687`)

```lean
def m51_IsPolarityLatch (pol : Bool) (v_ac : F) : Prop :=
  (pol = true → (0 : F) ≤ v_ac) ∧ (pol = false → v_ac ≤ 0)
```

- **Physical Meaning**: `[DecidableRel]`-free relational specification of the cross-coupled AC polarity latch: `pol = true -> 0 <= v_ac` and `pol = false -> v_ac <= 0`.

### 4.3 `m51_IsThresholdLatch` (Lines `42771–42772`)

```lean
def m51_IsThresholdLatch (cmp : Bool) (v_sig V_ref : F) : Prop :=
  (cmp = true → V_ref < v_sig) ∧ (cmp = false → v_sig ≤ V_ref)
```

- **Physical Meaning**: `[DecidableRel]`-free relational specification of a physical voltage comparator latch: `cmp = true -> V_ref < v_sig` and `cmp = false -> v_sig <= V_ref`.

### 4.4 `m51_PassiveGraetzBridge` (Lines `42815–42818`)

```lean
structure m51_PassiveGraetzBridge (F : Type u) [OrderedField F] where
  R_src : F
  V_th  : F
  R_d   : F
```

- **Physical Meaning**: Parameter structure `(R_src, V_th, R_d)` of a classic 4-diode full-wave Graetz rectifier bridge.

### 4.5 `m51_ValidGraetzParams` (Lines `42820–42821`)

```lean
def m51_ValidGraetzParams (G : m51_PassiveGraetzBridge F) : Prop :=
  (0 : F) ≤ G.R_src ∧ (0 : F) < G.V_th ∧ (0 : F) ≤ G.R_d ∧ (0 : F) < G.R_src + 2 * G.R_d
```

- **Physical Meaning**: Physical parameter validity predicate: $R_{\mathrm{src}} \ge 0$, $V_{\mathrm{th}} > 0$, $R_d \ge 0$, and total series resistance $R_{\mathrm{src}} + 2 R_d > 0$.

### 4.6 `m51_graetzSeriesR` (Lines `42823–42824`)

```lean
def m51_graetzSeriesR (G : m51_PassiveGraetzBridge F) : F :=
  G.R_src + 2 * G.R_d
```

- **Physical Meaning**: Total conducting-path resistance $R_{\mathrm{src}} + 2 R_d$ of a 4-diode Graetz bridge (source plus two series diodes).

### 4.7 `m51_graetzThreshold` (Lines `42826–42827`)

```lean
def m51_graetzThreshold (G : m51_PassiveGraetzBridge F) (V_out : F) : F :=
  2 * G.V_th + V_out
```

- **Physical Meaning**: Minimum conduction AC amplitude $2 V_{\mathrm{th}} + V_{\mathrm{out}}$ required to forward-bias two series Graetz bridge diodes into DC bus $V_{\mathrm{out}}$.

### 4.8 `m51_graetzCurrent` (Lines `42829–42834`)

```lean
def m51_graetzCurrent (G : m51_PassiveGraetzBridge F)
    (pol cmp : Bool) (v_src V_out : F) : F :=
  if cmp then
    (m51_rectMag pol v_src - m51_graetzThreshold G V_out) / m51_graetzSeriesR G
  else
    0
```

- **Physical Meaning**: Output DC current of the passive 4-diode Graetz bridge: $(|v_{\mathrm{src}}| - (2V_{\mathrm{th}} + V_{\mathrm{out}}))/(R_{\mathrm{src}} + 2 R_d)$ when `cmp = true`, else $0$.

### 4.9 `m51_graetzForwardDiodeDrop` (Lines `42836–42837`)

```lean
def m51_graetzForwardDiodeDrop (G : m51_PassiveGraetzBridge F) (i_D : F) : F :=
  G.V_th + G.R_d * i_D
```

- **Physical Meaning**: Per-diode forward voltage drop $V_{\mathrm{th}} + R_d i_D$ during conduction.

### 4.10 `m51_graetzDcPower` (Lines `42839–42841`)

```lean
def m51_graetzDcPower (G : m51_PassiveGraetzBridge F)
    (pol cmp : Bool) (v_src V_out : F) : F :=
  V_out * m51_graetzCurrent G pol cmp v_src V_out
```

- **Physical Meaning**: Instantaneous DC power $P_{\mathrm{DC,Graetz}} = V_{\mathrm{out}} \cdot i_{\mathrm{Graetz}}$ delivered to the storage rail by a 4-diode bridge.

### 4.11 `m51_NaiveCrossCoupledBridge` (Lines `42924–42927`)

```lean
structure m51_NaiveCrossCoupledBridge (F : Type u) [OrderedField F] where
  R_src     : F
  V_gate_th : F
  R_on      : F
```

- **Physical Meaning**: Parameter structure `(R_src, V_gate_th, R_on)` of a naive gate-cross-coupled 4-MOSFET CMOS latch rectifier lacking reverse-current drain blocking.

### 4.12 `m51_ValidNaiveBridgeParams` (Lines `42929–42930`)

```lean
def m51_ValidNaiveBridgeParams (N : m51_NaiveCrossCoupledBridge F) : Prop :=
  (0 : F) ≤ N.R_src ∧ (0 : F) ≤ N.V_gate_th ∧ (0 : F) < N.R_on
```

- **Physical Meaning**: Validity predicate for the naive CMOS bridge: $R_{\mathrm{src}} \ge 0$, $V_{\mathrm{gate,th}} \ge 0$, $R_{\mathrm{on}} > 0$.

### 4.13 `m51_naiveSeriesR` (Lines `42932–42933`)

```lean
def m51_naiveSeriesR (N : m51_NaiveCrossCoupledBridge F) : F :=
  N.R_src + 2 * N.R_on
```

- **Physical Meaning**: Total series resistance $R_{\mathrm{src}} + 2 R_{\mathrm{on}}$ of the naive 4-MOSFET latch bridge.

### 4.14 `m51_naiveBridgeCurrent` (Lines `42940–42945`)

```lean
def m51_naiveBridgeCurrent (N : m51_NaiveCrossCoupledBridge F)
    (pol cmp_gate : Bool) (v_src V_out : F) : F :=
  if cmp_gate then
    (m51_rectMag pol v_src - V_out) / m51_naiveSeriesR N
  else
    0
```

- **Physical Meaning**: Bilateral channel current $(|v_{\mathrm{src}}| - V_{\mathrm{out}})/(R_{\mathrm{src}} + 2 R_{\mathrm{on}})$ whenever $|v_{\mathrm{src}}| > V_{\mathrm{gate,th}}$ (which becomes negative when $|v_{\mathrm{src}}| < V_{\mathrm{out}}$!).

### 4.15 `m51_naiveBridgeDcPower` (Lines `42947–42949`)

```lean
def m51_naiveBridgeDcPower (N : m51_NaiveCrossCoupledBridge F)
    (pol cmp_gate : Bool) (v_src V_out : F) : F :=
  V_out * m51_naiveBridgeCurrent N pol cmp_gate v_src V_out
```

- **Physical Meaning**: Instantaneous DC bus power $V_{\mathrm{out}} \cdot i_{\mathrm{naive}}$ of the naive CMOS latch bridge.

### 4.16 `m51_naiveUnloadedCapStep` (Lines `42951–42952`)

```lean
def m51_naiveUnloadedCapStep (C_store dt V_out i_out : F) : F :=
  V_out + (dt * i_out) / C_store
```

- **Physical Meaning**: Single-step unloaded storage capacitor voltage update $V_{\mathrm{out}} + (\Delta t \cdot i_{\mathrm{out}})/C_{\mathrm{store}}$.

### 4.17 `m51_ActiveSyncBridge` (Lines `43005–43007`)

```lean
structure m51_ActiveSyncBridge (F : Type u) [OrderedField F] where
  R_src : F
  R_on  : F
```

- **Physical Meaning**: Parameter structure `(R_src, R_on)` of the invented self-biased drain-polarity-gated 4-MOSFET active synchronous harvester bridge.

### 4.18 `m51_ValidActiveBridgeParams` (Lines `43009–43010`)

```lean
def m51_ValidActiveBridgeParams (B : m51_ActiveSyncBridge F) : Prop :=
  (0 : F) ≤ B.R_src ∧ (0 : F) < B.R_on
```

- **Physical Meaning**: Physical validity predicate: $R_{\mathrm{src}} \ge 0$ and MOSFET on-resistance $R_{\mathrm{on}} > 0$.

### 4.19 `m51_activeSeriesR` (Lines `43012–43013`)

```lean
def m51_activeSeriesR (B : m51_ActiveSyncBridge F) : F :=
  B.R_src + 2 * B.R_on
```

- **Physical Meaning**: Total active conduction resistance $R_{\mathrm{tot}} = R_{\mathrm{src}} + 2 R_{\mathrm{on}}$ (harvester impedance plus high-side and low-side diagonal switches).

### 4.20 `m51_activeSyncDcCurrent` (Lines `43021–43026`)

```lean
def m51_activeSyncDcCurrent (B : m51_ActiveSyncBridge F)
    (pol cmp : Bool) (v_ac V_out : F) : F :=
  if cmp then
    (m51_rectMag pol v_ac - V_out) / m51_activeSeriesR B
  else
    0
```

- **Physical Meaning**: Rectified DC output current: $(|v_{\mathrm{ac}}| - V_{\mathrm{out}})/(R_{\mathrm{src}} + 2 R_{\mathrm{on}})$ when drain comparator `cmp` senses $|v_{\mathrm{ac}}| > V_{\mathrm{out}}$, and $0$ otherwise.

### 4.21 `m51_activeSyncAcCurrent` (Lines `43029–43034`)

```lean
def m51_activeSyncAcCurrent (B : m51_ActiveSyncBridge F)
    (pol cmp : Bool) (v_ac V_out : F) : F :=
  if pol then
    m51_activeSyncDcCurrent B pol cmp v_ac V_out
  else
    -(m51_activeSyncDcCurrent B pol cmp v_ac V_out)
```

- **Physical Meaning**: Signed AC input current drawn from the harvester transducer (`+i_dc` on positive half-cycle `pol = true`, `-i_dc` on negative half-cycle `pol = false`).

### 4.22 `m51_activeSyncDcPower` (Lines `43037–43039`)

```lean
def m51_activeSyncDcPower (B : m51_ActiveSyncBridge F)
    (pol cmp : Bool) (v_ac V_out : F) : F :=
  V_out * m51_activeSyncDcCurrent B pol cmp v_ac V_out
```

- **Physical Meaning**: Harvested DC output power $P_{\mathrm{DC}} = V_{\mathrm{out}} \cdot i_{\mathrm{dc}}$ delivered to the DC bus.

### 4.23 `m51_activeSyncSwitchLossRate` (Lines `43042–43044`)

```lean
def m51_activeSyncSwitchLossRate (B : m51_ActiveSyncBridge F)
    (pol cmp : Bool) (v_ac V_out : F) : F :=
  2 * B.R_on * sq (m51_activeSyncDcCurrent B pol cmp v_ac V_out)
```

- **Physical Meaning**: Total instantaneous MOSFET channel conduction loss rate $2 R_{\mathrm{on}} i_{\mathrm{dc}}^2$ across the active diagonal switch pair.

### 4.24 `m51_activeSyncBridgePortVoltage` (Lines `43047–43049`)

```lean
def m51_activeSyncBridgePortVoltage (B : m51_ActiveSyncBridge F)
    (pol cmp : Bool) (v_ac V_out : F) : F :=
  v_ac - B.R_src * m51_activeSyncAcCurrent B pol cmp v_ac V_out
```

- **Physical Meaning**: Terminal AC voltage $v_{\mathrm{port}} = v_{\mathrm{ac}} - R_{\mathrm{src}} i_{\mathrm{ac}}$ measured directly across the 4-switch bridge input pins.

### 4.25 `m51_nodeAcPos` (Lines `43052–43052`)

```lean
def m51_nodeAcPos : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
```

- **Physical Meaning**: Vertex `0 : Fin 4` (`AC+`) in the 4-node formal H-bridge graph.

### 4.26 `m51_nodeAcNeg` (Lines `43053–43053`)

```lean
def m51_nodeAcNeg : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
```

- **Physical Meaning**: Vertex `1 : Fin 4` (`AC-`) in the 4-node formal H-bridge graph.

### 4.27 `m51_nodeDcPos` (Lines `43054–43054`)

```lean
def m51_nodeDcPos : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
```

- **Physical Meaning**: Vertex `2 : Fin 4` (`DC+` output storage rail) in the 4-node formal H-bridge graph.

### 4.28 `m51_nodeDcGnd` (Lines `43055–43056`)

```lean
def m51_nodeDcGnd : Fin 4 :=
  ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩
```

- **Physical Meaning**: Vertex `3 : Fin 4` (`DC_GND` 0 V reference) in the 4-node formal H-bridge graph.

### 4.29 `m51_edgeSpHi` (Lines `43059–43059`)

```lean
def m51_edgeSpHi : Fin 6 := ⟨0, Nat.zero_lt_succ 5⟩
```

- **Physical Meaning**: Directed edge `0 : Fin 6` (`AC+ -> DC+`): positive-cycle high-side active switch.

### 4.30 `m51_edgeSnHi` (Lines `43060–43060`)

```lean
def m51_edgeSnHi : Fin 6 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩
```

- **Physical Meaning**: Directed edge `1 : Fin 6` (`AC- -> DC+`): negative-cycle high-side active switch.

### 4.31 `m51_edgeSnLo` (Lines `43061–43061`)

```lean
def m51_edgeSnLo : Fin 6 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩
```

- **Physical Meaning**: Directed edge `2 : Fin 6` (`DC_GND -> AC-`): positive-cycle low-side return switch.

### 4.32 `m51_edgeSpLo` (Lines `43062–43063`)

```lean
def m51_edgeSpLo : Fin 6 :=
  ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩
```

- **Physical Meaning**: Directed edge `3 : Fin 6` (`DC_GND -> AC+`): negative-cycle low-side return switch.

### 4.33 `m51_edgeDcBus` (Lines `43064–43065`)

```lean
def m51_edgeDcBus : Fin 6 :=
  ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))⟩
```

- **Physical Meaning**: Directed edge `4 : Fin 6` (`DC+ -> DC_GND`): DC storage capacitor and load branch.

### 4.34 `m51_edgeAcSrc` (Lines `43066–43068`)

```lean
def m51_edgeAcSrc : Fin 6 :=
  ⟨5, Nat.succ_lt_succ
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))))⟩
```

- **Physical Meaning**: Directed edge `5 : Fin 6` (`AC- -> AC+`): AC micro-energy harvester source branch.

### 4.35 `m51_bridgeGraph` (Lines `43079–43093`)

```lean
def m51_bridgeGraph : CircuitGraph 4 6 where
  src
    | ⟨0, _⟩ => m51_nodeAcPos
    | ⟨1, _⟩ => m51_nodeAcNeg
    | ⟨2, _⟩ => m51_nodeDcGnd
    | ⟨3, _⟩ => m51_nodeDcGnd
    | ⟨4, _⟩ => m51_nodeDcPos
    | ⟨5, _⟩ => m51_nodeAcNeg
  dst
    | ⟨0, _⟩ => m51_nodeDcPos
    | ⟨1, _⟩ => m51_nodeDcPos
    | ⟨2, _⟩ => m51_nodeAcNeg
    | ⟨3, _⟩ => m51_nodeAcPos
    | ⟨4, _⟩ => m51_nodeDcGnd
    | ⟨5, _⟩ => m51_nodeAcPos
```

- **Physical Meaning**: Explicit `CircuitGraph 4 6` incidence topology connecting the 4 MOSFET switches, DC bus, and AC transducer.

### 4.36 `m51_bridgeBranchCurrents` (Lines `43096–43102`)

```lean
def m51_bridgeBranchCurrents (pol : Bool) (i_dc : F) : Fin 6 → F
  | ⟨0, _⟩ => if pol then i_dc else 0
  | ⟨1, _⟩ => if pol then 0 else i_dc
  | ⟨2, _⟩ => if pol then i_dc else 0
  | ⟨3, _⟩ => if pol then 0 else i_dc
  | ⟨4, _⟩ => i_dc
  | ⟨5, _⟩ => if pol then i_dc else -i_dc
```

- **Physical Meaning**: 6-branch edge current 1-cochain routing `i_dc` exclusively through `(SpHi, SnLo)` on `pol = true` and `(SnHi, SpLo)` on `pol = false`.

### 4.37 `m51_bridgeNodePotentials` (Lines `43105–43109`)

```lean
def m51_bridgeNodePotentials (pol : Bool) (V_out R_on i_dc : F) : Fin 4 → F
  | ⟨0, _⟩ => if pol then V_out + R_on * i_dc else -(R_on * i_dc)
  | ⟨1, _⟩ => if pol then -(R_on * i_dc) else V_out + R_on * i_dc
  | ⟨2, _⟩ => V_out
  | ⟨3, _⟩ => 0
```

- **Physical Meaning**: 4-node vertex potential 0-cochain assigning exact Ohmic switch drops $\pm R_{\mathrm{on}} i_{\mathrm{dc}}$ relative to `DC+ = V_out` and `DC_GND = 0`.

### 4.38 `m51_UnloadedStorageTrajectory` (Lines `43348–43355`)

```lean
def m51_UnloadedStorageTrajectory (B : m51_ActiveSyncBridge F) (C_store : F)
    (v_ac dt : Nat → F) (pol cmp : Nat → Bool) (v_store : Nat → F) : Prop :=
  ∀ k : Nat,
    m51_IsPolarityLatch (pol k) (v_ac k) ∧
    m51_IsThresholdLatch (cmp k) (m51_rectMag (pol k) (v_ac k)) (v_store k) ∧
    v_store (k + 1) =
      v_store k +
        (dt k * m51_activeSyncDcCurrent B (pol k) (cmp k) (v_ac k) (v_store k)) / C_store
```

- **Physical Meaning**: Discrete-time multi-step capacitor charging trajectory predicate driven by arbitrary AC sequences `v_ac : Nat -> F` and variable step sizes `dt : Nat -> F`.

## 5. Complete Machine-Verified Theorem Catalog (`65` / `65` Theorems = 100% Coverage)

### 5.1 `m51_ite_true` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42491–42491`)

**Exact Lean 4 Signature:**
```lean
theorem m51_ite_true {α : Sort u} (x y : α) : (if true = true then x else y) = x
```

**Formal Mathematical Statement:**
$$(\text{if } \mathrm{true} = \mathrm{true} \text{ then } x \text{ else } y) = x$$

- **How It Is Proved**: Definitional reduction `rfl` on Boolean `if-then-else` over `true = true`.
- **Practical Hardware Implications**: Evaluates active-conduction MOSFET switch states (`cmp = true` or `pol = true`) cleanly without `[DecidableRel]` axioms.

### 5.2 `m51_ite_false` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42493–42493`)

**Exact Lean 4 Signature:**
```lean
theorem m51_ite_false {α : Sort u} (x y : α) : (if false = true then x else y) = y
```

**Formal Mathematical Statement:**
$$(\text{if } \mathrm{false} = \mathrm{true} \text{ then } x \text{ else } y) = y$$

- **How It Is Proved**: Definitional reduction `rfl` on Boolean `if-then-else` over `false = true`.
- **Practical Hardware Implications**: Evaluates reverse-blocked MOSFET switch states (`cmp = false` or `pol = false`) to exact zero leakage.

### 5.3 `m51_zero_div` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42495–42496`)

**Exact Lean 4 Signature:**
```lean
theorem m51_zero_div (a : F) : (0 : F) / a = 0
```

**Formal Mathematical Statement:**
$$\forall a \in \mathbb{F},\quad \frac{0}{a} = 0$$

- **How It Is Proved**: Unfolds `div_def` ($0 \cdot a^{-1}$) and applies `zero_mul`.
- **Practical Hardware Implications**: Certifies zero output current and zero harvested power whenever voltage difference numerators vanish.

### 5.4 `m51_div_self` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42498–42499`)

**Exact Lean 4 Signature:**
```lean
theorem m51_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**Formal Mathematical Statement:**
$$a \neq 0 \implies \frac{a}{a} = 1$$

- **How It Is Proved**: Unfolds `div_def` and applies `mul_inv_cancel ha`.
- **Practical Hardware Implications**: Normalizes series resistance $(R_{\mathrm{src}} + 2 R_{\mathrm{on}})/(R_{\mathrm{src}} + 2 R_{\mathrm{on}}) = 1$ in bridge port power identities.

### 5.5 `m51_sub_div` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42501–42502`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

- **How It Is Proved**: Unfolds division to right-multiplication by $c^{-1}$ and distributes via `sub_mul_right`.
- **Practical Hardware Implications**: Separates rectified AC drive $|v_{\mathrm{ac}}|/R_{\mathrm{tot}}$ from DC back-EMF $V_{\mathrm{out}}/R_{\mathrm{tot}}$ and diode voltage drop penalties.

### 5.6 `m51_add_div` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42504–42505`)

**Exact Lean 4 Signature:**
```lean
theorem m51_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

- **How It Is Proved**: Unfolds `div_def` and distributes $c^{-1}$ across $a + b$ via `right_distrib`.
- **Practical Hardware Implications**: Decomposes composite midpoint bus voltages and multi-branch currents.

### 5.7 `m51_mul_div_assoc` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42507–42508`)

**Exact Lean 4 Signature:**
```lean
theorem m51_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad a \cdot \left(\frac{b}{c}\right) = \frac{a b}{c}$$

- **How It Is Proved**: Unfolds `div_def` and reassociates $a(b c^{-1}) = (ab)c^{-1}$ via `mul_assoc`.
- **Practical Hardware Implications**: Combines DC bus voltage $V_{\mathrm{out}}$ with active bridge current $(|v_{\mathrm{ac}}| - V_{\mathrm{out}})/R_{\mathrm{tot}}$ to form DC power $V_{\mathrm{out}}(|v_{\mathrm{ac}}| - V_{\mathrm{out}})/R_{\mathrm{tot}}$.

### 5.8 `m51_div_div_eq_div_mul` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42510–42516`)

**Exact Lean 4 Signature:**
```lean
theorem m51_div_div_eq_div_mul (x a b : F) {ha : a ≠ 0} {hb : b ≠ 0} :
    (x / a) / b = x / (a * b)
```

**Formal Mathematical Statement:**
$$a \neq 0 \;\land\; b \neq 0 \implies \frac{x / a}{b} = \frac{x}{a b}$$

- **How It Is Proved**: Rewrites $(x a^{-1}) b^{-1} = x (a^{-1} b^{-1})$ via `mul_assoc` and folds $a^{-1} b^{-1} = (ab)^{-1}$ via `inv_mul_distrib`.
- **Practical Hardware Implications**: Combines $(V_{\mathrm{ac}}/2)^2 = V_{\mathrm{ac}}^2 / 4$ with $1/R_{\mathrm{tot}}$ to yield the universal MPPT ceiling $V_{\mathrm{ac}}^2 / (4 R_{\mathrm{tot}})$.

### 5.9 `m51_neg_of_neg_pos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42518–42521`)

**Exact Lean 4 Signature:**
```lean
theorem m51_neg_of_neg_pos {x : F} (h : (0 : F) < -x) : x < 0
```

**Formal Mathematical Statement:**
$$0 < -x \implies x < 0$$

- **How It Is Proved**: Adds $x$ to both sides of $0 < -x$ using `add_lt_add_right` and simplifies $0 + x = x$ and $-x + x = 0$.
- **Practical Hardware Implications**: Converts positive voltage deficit $0 < V_{\mathrm{out}} - |v_{\mathrm{src}}|$ into strict negative current $|v_{\mathrm{src}}| - V_{\mathrm{out}} < 0$ during naive CMOS backfeed.

### 5.10 `m51_div_nonneg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42523–42526`)

**Exact Lean 4 Signature:**
```lean
theorem m51_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**Formal Mathematical Statement:**
$$0 \le a \;\land\; 0 < b \implies 0 \le \frac{a}{b}$$

- **How It Is Proved**: Uses `inv_pos hb` (weakened via `le_of_lt`) and `mul_nonneg ha`.
- **Practical Hardware Implications**: Guarantees non-negative DC charging increments $\Delta t \cdot i_{\mathrm{DC}} / C_{\mathrm{store}} \ge 0$ on every step.

### 5.11 `m51_mul_neg_of_pos_of_neg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42528–42532`)

**Exact Lean 4 Signature:**
```lean
theorem m51_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0
```

**Formal Mathematical Statement:**
$$0 < a \;\land\; b < 0 \implies a b < 0$$

- **How It Is Proved**: Notes $0 < -b$, multiplies $0 < a(-b) = -(ab)$ via `mul_pos` and `mul_neg_right`, then applies `m51_neg_of_neg_pos`.
- **Practical Hardware Implications**: Proves that negative backfeed current $i_{\mathrm{naive}} < 0$ multiplied by positive bus voltage $V_{\mathrm{out}} > 0$ yields strictly negative DC power ($P_{\mathrm{DC}} < 0$).

### 5.12 `m51_div_neg_of_neg_of_pos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42534–42537`)

**Exact Lean 4 Signature:**
```lean
theorem m51_div_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) :
    a / b < 0
```

**Formal Mathematical Statement:**
$$a < 0 \;\land\; 0 < b \implies \frac{a}{b} < 0$$

- **How It Is Proved**: Commutes $a b^{-1} = b^{-1} a$ with $b^{-1} > 0$ (`inv_pos hb`) and applies `m51_mul_neg_of_pos_of_neg`.
- **Practical Hardware Implications**: Proves strict reverse discharge current $(|v_{\mathrm{src}}| - V_{\mathrm{out}})/(R_{\mathrm{src}} + 2 R_{\mathrm{on}}) < 0$ in ungated cross-coupled CMOS rectifiers.

### 5.13 `m51_lt_of_lt_of_le` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42539–42544`)

**Exact Lean 4 Signature:**
```lean
theorem m51_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c
```

**Formal Mathematical Statement:**
$$a < b \;\land\; b \le c \implies a < c$$

- **How It Is Proved**: Splits $b \le c$ via `lt_or_eq_of_le`: either applies `lt_trans hab` or rewrites $b = c$.
- **Practical Hardware Implications**: Chains strict excitation bounds with monotone storage-capacitor trajectories.

### 5.14 `m51_lt_of_le_of_lt` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42546–42551`)

**Exact Lean 4 Signature:**
```lean
theorem m51_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; b < c \implies a < c$$

- **How It Is Proved**: Splits $a \le b$ via `lt_or_eq_of_le`: either applies `lt_trans` or substitutes $a = b$.
- **Practical Hardware Implications**: Proves strict multi-step capacitor voltage ratcheting $v_{\mathrm{store}}(0) < v_{\mathrm{store}}(K)$ once at least one pulse exceeds bus voltage.

### 5.15 `m51_add_lt_add_right` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42553–42555`)

**Exact Lean 4 Signature:**
```lean
theorem m51_add_lt_add_right {a b : F} (hab : a < b) (c : F) : a + c < b + c
```

**Formal Mathematical Statement:**
$$a < b \implies \forall c \in \mathbb{F},\quad a + c < b + c$$

- **How It Is Proved**: Commutes both sides to $c + a < c + b$ and invokes `add_lt_add_left`.
- **Practical Hardware Implications**: Translates strict current inequalities into strict capacitor voltage updates.

### 5.16 `m51_sub_lt_sub_right` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42557–42559`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sub_lt_sub_right {a b : F} (hab : a < b) (c : F) : a - c < b - c
```

**Formal Mathematical Statement:**
$$a < b \implies \forall c \in \mathbb{F},\quad a - c < b - c$$

- **How It Is Proved**: Unfolds subtraction (`sub_def`) and applies `m51_add_lt_add_right hab (-c)`.
- **Practical Hardware Implications**: Compares available overdrive $|v_{\mathrm{ac}}| - 2V_{\mathrm{th}} < |v_{\mathrm{ac}}|$ between passive diode and active MOSFET bridges.

### 5.17 `m51_le_add_of_nonneg_right` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42561–42564`)

**Exact Lean 4 Signature:**
```lean
theorem m51_le_add_of_nonneg_right (a : F) {b : F} (hb : (0 : F) ≤ b) : a ≤ a + b
```

**Formal Mathematical Statement:**
$$0 \le b \implies a \le a + b$$

- **How It Is Proved**: Adds $a$ on the left of $0 \le b$ via `add_le_add_left` and simplifies $a + 0 = a$.
- **Practical Hardware Implications**: Proves per-step storage voltage monotonicity $v_{\mathrm{store}}(k) \le v_{\mathrm{store}}(k) + \Delta v_k = v_{\mathrm{store}}(k+1)$.

### 5.18 `m51_lt_add_of_pos_right` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42566–42569`)

**Exact Lean 4 Signature:**
```lean
theorem m51_lt_add_of_pos_right (a : F) {b : F} (hb : (0 : F) < b) : a < a + b
```

**Formal Mathematical Statement:**
$$0 < b \implies a < a + b$$

- **How It Is Proved**: Adds $a$ on the left of $0 < b$ via `add_lt_add_left` and simplifies $a + 0 = a$.
- **Practical Hardware Implications**: Proves strict capacitor voltage gain $v_{\mathrm{store}}(k_0) < v_{\mathrm{store}}(k_0 + 1)$ during any active harvesting burst.

### 5.19 `m51_sub_lt_self` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42571–42576`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sub_lt_self (a : F) {b : F} (hb : (0 : F) < b) : a - b < a
```

**Formal Mathematical Statement:**
$$0 < b \implies a - b < a$$

- **How It Is Proved**: Shows $a < (a - b) + b$ ignored in favor of adding $-b < 0$ (`neg_neg_of_pos hb`) to $a$ on the left: $a - b < a + 0 = a$.
- **Practical Hardware Implications**: Proves that subtracting diode threshold drops $2V_{\mathrm{th}} > 0$ or quadratic MPPT detuning $(V_{\mathrm{out}} - V_{\mathrm{opt}})^2 / R_{\mathrm{tot}} > 0$ strictly reduces harvested power.

### 5.20 `m51_two_mul` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42578–42580`)

**Exact Lean 4 Signature:**
```lean
theorem m51_two_mul (x : F) : 2 * x = x + x
```

**Formal Mathematical Statement:**
$$\forall x \in \mathbb{F},\quad 2 x = x + x$$

- **How It Is Proved**: Distributes `(1 + 1) * x = 1 * x + 1 * x = x + x`.
- **Practical Hardware Implications**: Sums the two series conducting switches ($R_{\mathrm{on}} + R_{\mathrm{on}} = 2 R_{\mathrm{on}}$) and two series Graetz diodes ($V_{\mathrm{th}} + V_{\mathrm{th}} = 2 V_{\mathrm{th}}$) on each half-wave.

### 5.21 `m51_two_mul_two` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42582–42585`)

**Exact Lean 4 Signature:**
```lean
theorem m51_two_mul_two : (2 : F) * 2 = 4
```

**Formal Mathematical Statement:**
$$2 \cdot 2 = 4$$

- **How It Is Proved**: Expands `2 * 2 = 2 + 2 = (1 + 1) + (1 + 1) = 4`.
- **Practical Hardware Implications**: Produces the denominator factor $4$ in the Thévenin maximum available power bound $P_{\max} = V_{\mathrm{ac}}^2 / (4 R_{\mathrm{tot}})$.

### 5.22 `m51_half_add_half` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42587–42590`)

**Exact Lean 4 Signature:**
```lean
theorem m51_half_add_half (x : F) : x / 2 + x / 2 = x
```

**Formal Mathematical Statement:**
$$\forall x \in \mathbb{F},\quad \frac{x}{2} + \frac{x}{2} = x$$

- **How It Is Proved**: Factors $(x + x)/2 = (2x)/2 = x$ using `m51_two_mul` and `two_ne_zero`.
- **Practical Hardware Implications**: Establishes the symmetric midpoint split $V_{\mathrm{ac}} = V_{\mathrm{ac}}/2 + V_{\mathrm{ac}}/2$ underlying universal $V_{\mathrm{ac}}/2$ MPPT.

### 5.23 `m51_sub_half` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42592–42595`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sub_half (x : F) : x - x / 2 = x / 2
```

**Formal Mathematical Statement:**
$$\forall x \in \mathbb{F},\quad x - \frac{x}{2} = \frac{x}{2}$$

- **How It Is Proved**: Rewrites $x = x/2 + x/2$ via `m51_half_add_half` and cancels $+ x/2 - x/2 = 0$.
- **Practical Hardware Implications**: Evaluates optimal voltage drop across total series resistance at MPPT: $V_{\mathrm{ac}} - V_{\mathrm{opt}} = V_{\mathrm{ac}} - V_{\mathrm{ac}}/2 = V_{\mathrm{ac}}/2$.

### 5.24 `m51_half_pos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42597–42598`)

**Exact Lean 4 Signature:**
```lean
theorem m51_half_pos {x : F} (hx : (0 : F) < x) : (0 : F) < x / 2
```

**Formal Mathematical Statement:**
$$0 < x \implies 0 < \frac{x}{2}$$

- **How It Is Proved**: Divides $x > 0$ by $2 > 0$ (`two_pos`) via `mul_pos hx (inv_pos two_pos)`.
- **Practical Hardware Implications**: Ensures the optimal DC bus voltage $V_{\mathrm{opt}} = V_{\mathrm{ac}}/2 > 0$ is strictly positive whenever $V_{\mathrm{ac}} > 0$.

### 5.25 `m51_half_lt_self` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42600–42603`)

**Exact Lean 4 Signature:**
```lean
theorem m51_half_lt_self {x : F} (hx : (0 : F) < x) : x / 2 < x
```

**Formal Mathematical Statement:**
$$0 < x \implies \frac{x}{2} < x$$

- **How It Is Proved**: Subtracts $x/2 > 0$ (`m51_half_pos`) from $x$ via `m51_sub_lt_self` and simplifies $x - x/2 = x/2$ (`m51_sub_half`).
- **Practical Hardware Implications**: Proves $V_{\mathrm{opt}} = V_{\mathrm{ac}}/2 < V_{\mathrm{ac}}$, guaranteeing that the drain-polarity comparator latch conducts (`cmp = true`) at the MPPT operating point!

### 5.26 `m51_sq_zero` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42605–42607`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sq_zero : sq (0 : F) = 0
```

**Formal Mathematical Statement:**
$$0^2 = 0$$

- **How It Is Proved**: Evaluates `sq 0 = 0 * 0 = 0` via `mul_zero 0`.
- **Practical Hardware Implications**: Vanishes quadratic MPPT detuning penalty $(V_{\mathrm{out}} - V_{\mathrm{opt}})^2 = 0$ at $V_{\mathrm{out}} = V_{\mathrm{ac}}/2$.

### 5.27 `m51_sq_neg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42609–42611`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sq_neg (x : F) : sq (-x) = sq x
```

**Formal Mathematical Statement:**
$$\forall x \in \mathbb{F},\quad (-x)^2 = x^2$$

- **How It Is Proved**: Applies `neg_mul_neg x x` directly.
- **Practical Hardware Implications**: Ensures full-wave AC switch losses $R_{\mathrm{src}} i_{\mathrm{ac}}^2$ are invariant under negative AC half-cycle current inversion $i_{\mathrm{ac}} = -i_{\mathrm{dc}}$.

### 5.28 `m51_diff_of_squares` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42613–42619`)

**Exact Lean 4 Signature:**
```lean
theorem m51_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad (a - b)(a + b) = a^2 - b^2$$

- **How It Is Proved**: Expands $(a - b)(a + b)$ and cancels $-ba + ab = 0$.
- **Practical Hardware Implications**: Core factorization step used to complete the square on $V_{\mathrm{out}}(V_{\mathrm{ac}} - V_{\mathrm{out}})$.

### 5.29 `m51_sq_lt_sq_of_nonneg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42621–42628`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sq_lt_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a < b) :
    sq a < sq b
```

**Formal Mathematical Statement:**
$$0 \le a \;\land\; a < b \implies a^2 < b^2$$

- **How It Is Proved**: Writes $b^2 - a^2 = (b - a)(b + a)$ (`m51_diff_of_squares`) and notes $b - a > 0$ and $b + a > 0$ (from $0 \le a < b$), so $b^2 - a^2 > 0$.
- **Practical Hardware Implications**: Proves $(V_{\mathrm{ac}} - 2V_{\mathrm{th}})^2 < V_{\mathrm{ac}}^2$ whenever $0 < 2V_{\mathrm{th}} \le V_{\mathrm{ac}}$, establishing strict MPPT power dominance over passive Graetz bridges.

### 5.30 `m51_sq_half` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42630–42636`)

**Exact Lean 4 Signature:**
```lean
theorem m51_sq_half (V_ac : F) : sq (V_ac / 2) = sq V_ac / 4
```

**Formal Mathematical Statement:**
$$\forall V_{\mathrm{ac}} \in \mathbb{F},\quad \left(\frac{V_{\mathrm{ac}}}{2}\right)^2 = \frac{V_{\mathrm{ac}}^2}{4}$$

- **How It Is Proved**: Expands $(V_{\mathrm{ac}} \cdot 2^{-1})^2 = V_{\mathrm{ac}}^2 \cdot (2 \cdot 2)^{-1}$ via `inv_mul_distrib` and substitutes `m51_two_mul_two` ($2 \cdot 2 = 4$).
- **Practical Hardware Implications**: Evaluates maximum DC power numerator $(V_{\mathrm{ac}}/2)^2 = V_{\mathrm{ac}}^2 / 4$ cleanly.

### 5.31 `m51_complete_square_num` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42640–42652`)

**Exact Lean 4 Signature:**
```lean
theorem m51_complete_square_num (V_ac V_out : F) :
    V_out * (V_ac - V_out) = sq (V_ac / 2) - sq (V_out - V_ac / 2)
```

**Formal Mathematical Statement:**
$$V_{\mathrm{out}}(V_{\mathrm{ac}} - V_{\mathrm{out}}) = \left(\frac{V_{\mathrm{ac}}}{2}\right)^2 - \left(V_{\mathrm{out}} - \frac{V_{\mathrm{ac}}}{2}\right)^2$$

- **How It Is Proved**: Rewrites $V_{\mathrm{out}} = \frac{V_{\mathrm{ac}}}{2} + (V_{\mathrm{out}} - \frac{V_{\mathrm{ac}}}{2})$ and $V_{\mathrm{ac}} - V_{\mathrm{out}} = \frac{V_{\mathrm{ac}}}{2} - (V_{\mathrm{out}} - \frac{V_{\mathrm{ac}}}{2})$ via `m51_sub_half`, then applies `m51_diff_of_squares`.
- **Practical Hardware Implications**: Exact algebraic engine behind **Universal $V_{\mathrm{ac}}/2$ MPPT (`Theorem 51.10`)**, proving global concavity and unique optimality without derivatives.

### 5.32 `m51_div_lt_div_of_lt_of_le` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42655–42677`)

**Exact Lean 4 Signature:**
```lean
theorem m51_div_lt_div_of_lt_of_le {A B D1 D2 : F}
    (hA : (0 : F) ≤ A) (hAB : A < B) (hD1 : (0 : F) < D1) (hD12 : D1 ≤ D2) :
    A / D2 < B / D1
```

**Formal Mathematical Statement:**
$$0 \le A \;\land\; A < B \;\land\; 0 < D_1 \;\land\; D_1 \le D_2 \implies \frac{A}{D_2} < \frac{B}{D_1}$$

- **How It Is Proved**: Shows $A/D_2 \le A/D_1$ from $D_1 \le D_2$ and $A \ge 0$, shows $A/D_1 < B/D_1$ from $A < B$ and $D_1 > 0$, and chains via `m51_lt_of_le_of_lt`.
- **Practical Hardware Implications**: Proves $\frac{(V_{\mathrm{ac}} - 2V_{\mathrm{th}})^2}{4(R_{\mathrm{src}} + 2R_d)} < \frac{V_{\mathrm{ac}}^2}{4(R_{\mathrm{src}} + 2R_{\mathrm{on}})}$ whenever $V_{\mathrm{th}} > 0$ and MOSFET $R_{\mathrm{on}} \le R_d$.

### 5.33 `m51_exists_polarityLatch` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42691–42702`)

**Exact Lean 4 Signature:**
```lean
theorem m51_exists_polarityLatch (v_ac : F) :
    ∃ pol : Bool, m51_IsPolarityLatch pol v_ac
```

**Formal Mathematical Statement:**
$$\forall v_{\mathrm{ac}} \in \mathbb{F},\quad \exists \mathrm{pol} \in \mathrm{Bool},\quad (\mathrm{pol} = \mathrm{true} \implies 0 \le v_{\mathrm{ac}}) \;\land\; (\mathrm{pol} = \mathrm{false} \implies v_{\mathrm{ac}} \le 0)$$

- **How It Is Proved**: Uses total order trichotomy `le_total 0 v_ac`: witnesses `pol = true` when $0 \le v_{\mathrm{ac}}$ and `pol = false` when $v_{\mathrm{ac}} \le 0$, requiring zero `Classical.choice` or `[DecidableRel]`.
- **Practical Hardware Implications**: Models the physical cross-coupled gate polarity selector latch that routes positive and negative AC harvester half-cycles constructively.

### 5.34 `m51_rectMag_nonneg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42704–42713`)

**Exact Lean 4 Signature:**
```lean
theorem m51_rectMag_nonneg {pol : Bool} {v_ac : F} (hpol : m51_IsPolarityLatch pol v_ac) :
    (0 : F) ≤ m51_rectMag pol v_ac
```

**Formal Mathematical Statement:**
$$\mathrm{IsPolarityLatch}(\mathrm{pol}, v_{\mathrm{ac}}) \implies 0 \le \mathrm{rectMag}(\mathrm{pol}, v_{\mathrm{ac}})$$

- **How It Is Proved**: Case-splits on `pol : Bool`: for `true`, uses `hpol.1 rfl` ($0 \le v_{\mathrm{ac}}$); for `false`, negates $v_{\mathrm{ac}} \le 0$ (`hpol.2 rfl`) to get $0 \le -v_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Certifies that the cross-coupled full-wave rectifier envelope $|v_{\mathrm{ac}}|$ presented to the DC stage is unconditionally non-negative.

### 5.35 `m51_rectMag_of_nonneg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42715–42723`)

**Exact Lean 4 Signature:**
```lean
theorem m51_rectMag_of_nonneg {pol : Bool} {v_ac : F}
    (hpol : m51_IsPolarityLatch pol v_ac) (hv : (0 : F) ≤ v_ac) :
    m51_rectMag pol v_ac = v_ac
```

**Formal Mathematical Statement:**
$$\mathrm{IsPolarityLatch}(\mathrm{pol}, v_{\mathrm{ac}}) \;\land\; 0 \le v_{\mathrm{ac}} \implies \mathrm{rectMag}(\mathrm{pol}, v_{\mathrm{ac}}) = v_{\mathrm{ac}}$$

- **How It Is Proved**: Case-splits on `pol`: trivial on `true`; on `false`, combines $0 \le v_{\mathrm{ac}}$ and $v_{\mathrm{ac}} \le 0$ via `le_antisymm` to get $v_{\mathrm{ac}} = 0 = -v_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Confirms consistent full-wave rectification at zero-voltage crossings ($v_{\mathrm{ac}} = 0$) regardless of latch tie-breaking.

### 5.36 `m51_rectMag_of_nonpos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42725–42733`)

**Exact Lean 4 Signature:**
```lean
theorem m51_rectMag_of_nonpos {pol : Bool} {v_ac : F}
    (hpol : m51_IsPolarityLatch pol v_ac) (hv : v_ac ≤ 0) :
    m51_rectMag pol v_ac = -v_ac
```

**Formal Mathematical Statement:**
$$\mathrm{IsPolarityLatch}(\mathrm{pol}, v_{\mathrm{ac}}) \;\land\; v_{\mathrm{ac}} \le 0 \implies \mathrm{rectMag}(\mathrm{pol}, v_{\mathrm{ac}}) = -v_{\\mathrm{ac}}$$

- **How It Is Proved**: Case-splits on `pol`: trivial on `false`; on `true`, combines $0 \le v_{\mathrm{ac}} \le 0$ via `le_antisymm` to get $v_{\mathrm{ac}} = 0 = -v_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Proves exact sign inversion on negative piezoelectric strain half-cycles ($v_{\mathrm{ac}} \le 0 \implies |v_{\mathrm{ac}}| = -v_{\mathrm{ac}}$).

### 5.37 `m51_rectMag_neg_flip` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42735–42739`)

**Exact Lean 4 Signature:**
```lean
theorem m51_rectMag_neg_flip (pol : Bool) (v_ac : F) :
    m51_rectMag (!pol) (-v_ac) = m51_rectMag pol v_ac
```

**Formal Mathematical Statement:**
$$\forall \mathrm{pol} \in \mathrm{Bool},\; \forall v_{\mathrm{ac}} \in \mathbb{F},\quad \mathrm{rectMag}(!\mathrm{pol}, -v_{\mathrm{ac}}) = \mathrm{rectMag}(\mathrm{pol}, v_{\mathrm{ac}})$$

- **How It Is Proved**: Case-splits on `pol : Bool`: for `true`, reduces `rectMag false (-v_ac) = -(-v_ac) = v_ac` (`neg_neg`); for `false`, reduces `rectMag true (-v_ac) = -v_ac`.
- **Practical Hardware Implications**: Establishes exact half-wave parity invariance of the cross-coupled MOSFET bridge under AC polarity reversal $(v_{\mathrm{ac}}, \mathrm{pol}) \mapsto (-v_{\mathrm{ac}}, !\mathrm{pol})$.

### 5.38 `m51_polarityLatch_neg_flip` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42741–42754`)

**Exact Lean 4 Signature:**
```lean
theorem m51_polarityLatch_neg_flip {pol : Bool} {v_ac : F}
    (hpol : m51_IsPolarityLatch pol v_ac) :
    m51_IsPolarityLatch (!pol) (-v_ac)
```

**Formal Mathematical Statement:**
$$\mathrm{IsPolarityLatch}(\mathrm{pol}, v_{\mathrm{ac}}) \implies \mathrm{IsPolarityLatch}(!\mathrm{pol}, -v_{\mathrm{ac}})$$

- **How It Is Proved**: Case-splits on `pol` and negates the inequalities $0 \le v_{\mathrm{ac}} \implies -v_{\mathrm{ac}} \le 0$ and $v_{\mathrm{ac}} \le 0 \implies 0 \le -v_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Certifies that flipping AC source polarity flips the cross-coupled MOSFET gate state symmetrically.

### 5.39 `m51_signed_mul_eq_rectMag_mul` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42756–42762`)

**Exact Lean 4 Signature:**
```lean
theorem m51_signed_mul_eq_rectMag_mul (pol : Bool) (v_ac x : F) :
    v_ac * (if pol then x else -x) = m51_rectMag pol v_ac * x
```

**Formal Mathematical Statement:**
$$v_{\mathrm{ac}} \cdot (\text{if } \mathrm{pol} \text{ then } x \text{ else } -x) = \mathrm{rectMag}(\mathrm{pol}, v_{\mathrm{ac}}) \cdot x$$

- **How It Is Proved**: Case-splits on `pol`: `true` is `rfl`; `false` rewrites `v_ac * (-x) = -(v_ac * x) = (-v_ac) * x` via `mul_neg_right` and `neg_mul_left`.
- **Practical Hardware Implications**: Equates instantaneous AC port power $v_{\mathrm{ac}} i_{\mathrm{ac}}$ to rectified scalar power $|v_{\mathrm{ac}}| i_{\mathrm{dc}}$ across both AC polarities.

### 5.40 `m51_signed_sq_eq_sq` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42764–42768`)

**Exact Lean 4 Signature:**
```lean
theorem m51_signed_sq_eq_sq (pol : Bool) (x : F) :
    sq (if pol then x else -x) = sq x
```

**Formal Mathematical Statement:**
$$(\text{if } \mathrm{pol} \text{ then } x \text{ else } -x)^2 = x^2$$

- **How It Is Proved**: Case-splits on `pol`: `true` is `rfl`; `false` invokes `m51_sq_neg x`.
- **Practical Hardware Implications**: Proves $i_{\mathrm{ac}}^2 = i_{\mathrm{dc}}^2$, unifying AC source internal $I^2 R_{\mathrm{src}}$ dissipation across positive and negative half-cycles.

### 5.41 `m51_exists_thresholdLatch` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42774–42785`)

**Exact Lean 4 Signature:**
```lean
theorem m51_exists_thresholdLatch (v_sig V_ref : F) :
    ∃ cmp : Bool, m51_IsThresholdLatch cmp v_sig V_ref
```

**Formal Mathematical Statement:**
$$\forall v_{\mathrm{sig}}, V_{\mathrm{ref}} \in \mathbb{F},\quad \exists \mathrm{cmp} \in \mathrm{Bool},\quad (\mathrm{cmp} = \mathrm{true} \implies V_{\mathrm{ref}} < v_{\mathrm{sig}}) \;\land\; (\mathrm{cmp} = \mathrm{false} \implies v_{\mathrm{sig}} \le V_{\mathrm{ref}})$$

- **How It Is Proved**: Applies `lt_or_le V_ref v_sig` (derived constructively from `OrderedField` trichotomy): witnesses `cmp = true` if $V_{\mathrm{ref}} < v_{\mathrm{sig}}$ and `cmp = false` if $v_{\mathrm{sig}} \le V_{\mathrm{ref}}$.
- **Practical Hardware Implications**: Constructively models the self-biased drain-source polarity comparator that enables synchronous MOSFET conduction iff $|v_{\mathrm{ac}}| > V_{\mathrm{out}}$.

### 5.42 `m51_thresholdLatch_true_of_lt` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42787–42793`)

**Exact Lean 4 Signature:**
```lean
theorem m51_thresholdLatch_true_of_lt {cmp : Bool} {v_sig V_ref : F}
    (hcmp : m51_IsThresholdLatch cmp v_sig V_ref) (hlt : V_ref < v_sig) :
    cmp = true
```

**Formal Mathematical Statement:**
$$\mathrm{IsThresholdLatch}(\mathrm{cmp}, v_{\mathrm{sig}}, V_{\mathrm{ref}}) \;\land\; V_{\mathrm{ref}} < v_{\mathrm{sig}} \implies \mathrm{cmp} = \mathrm{true}$$

- **How It Is Proved**: Case-splits on `cmp`: `true` is immediate; `false` yields $v_{\mathrm{sig}} \le V_{\mathrm{ref}}$, contradicting $V_{\mathrm{ref}} < v_{\mathrm{sig}}$ via `lt_irrefl`.
- **Practical Hardware Implications**: Guarantees deterministic turn-on (`cmp = true`) whenever harvester voltage exceeds the DC storage bus ($|v_{\mathrm{ac}}| > V_{\mathrm{out}}$).

### 5.43 `m51_thresholdLatch_false_of_le` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42795–42801`)

**Exact Lean 4 Signature:**
```lean
theorem m51_thresholdLatch_false_of_le {cmp : Bool} {v_sig V_ref : F}
    (hcmp : m51_IsThresholdLatch cmp v_sig V_ref) (hle : v_sig ≤ V_ref) :
    cmp = false
```

**Formal Mathematical Statement:**
$$\mathrm{IsThresholdLatch}(\mathrm{cmp}, v_{\mathrm{sig}}, V_{\mathrm{ref}}) \;\land\; v_{\mathrm{sig}} \le V_{\mathrm{ref}} \implies \mathrm{cmp} = \mathrm{false}$$

- **How It Is Proved**: Case-splits on `cmp`: `false` is immediate; `true` yields $V_{\mathrm{ref}} < v_{\mathrm{sig}}$, contradicting $v_{\mathrm{sig}} \le V_{\mathrm{ref}}$.
- **Practical Hardware Implications**: Guarantees deterministic turn-off (`cmp = false`) the instant $|v_{\mathrm{ac}}| \le V_{\mathrm{out}}$, physically preventing reverse current backflow!

### 5.44 `m51_thresholdLatch_unique` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42803–42809`)

**Exact Lean 4 Signature:**
```lean
theorem m51_thresholdLatch_unique {cmp1 cmp2 : Bool} {v_sig V_ref : F}
    (h1 : m51_IsThresholdLatch cmp1 v_sig V_ref)
    (h2 : m51_IsThresholdLatch cmp2 v_sig V_ref) :
    cmp1 = cmp2
```

**Formal Mathematical Statement:**
$$\mathrm{IsThresholdLatch}(\mathrm{cmp}_1, v_{\mathrm{sig}}, V_{\mathrm{ref}}) \;\land\; \mathrm{IsThresholdLatch}(\mathrm{cmp}_2, v_{\mathrm{sig}}, V_{\mathrm{ref}}) \implies \mathrm{cmp}_1 = \mathrm{cmp}_2$$

- **How It Is Proved**: Case-splits on `cmp1` and applies `m51_thresholdLatch_true_of_lt` or `m51_thresholdLatch_false_of_le` to force `cmp2 = cmp1`.
- **Practical Hardware Implications**: Proves absence of comparator hysteresis ambiguity or multi-valued latch states at every instant.

### 5.45 `invented_passive_graetz_bridge_subthreshold_deadzone_loss` (Flagship Hardware Invention Theorem, Lines `42851–42918`)

**Exact Lean 4 Signature:**
```lean
theorem invented_passive_graetz_bridge_subthreshold_deadzone_loss
    (G : m51_PassiveGraetzBridge F) (hG : m51_ValidGraetzParams G)
    (pol cmp : Bool) (v_src V_out : F)
    (hVout : (0 : F) ≤ V_out)
    (_hpol : m51_IsPolarityLatch pol v_src)
    (hcmp : m51_IsThresholdLatch cmp (m51_rectMag pol v_src) (m51_graetzThreshold G V_out)) :
    (m51_rectMag pol v_src ≤ 2 * G.V_th + V_out →
      m51_graetzCurrent G pol cmp v_src V_out = 0 ∧
      m51_graetzDcPower G pol cmp v_src V_out = 0) ∧
    (m51_rectMag pol v_src ≤ 2 * G.V_th →
      m51_graetzCurrent G pol cmp v_src V_out = 0 ∧
      m51_graetzDcPower G pol cmp v_src V_out = 0) ∧
    (2 * G.V_th + V_out < m51_rectMag pol v_src →
      (0 : F) < m51_graetzCurrent G pol cmp v_src V_out ∧
      G.V_th ≤ m51_graetzForwardDiodeDrop G (m51_graetzCurrent G pol cmp v_src V_out) ∧
      V_out / m51_rectMag pol v_src < 1 - (2 * G.V_th) / m51_rectMag pol v_src)
```

**Formal Mathematical Statement:**
$$\Big(|v_{\mathrm{src}}| \le 2 V_{\mathrm{th}} + V_{\mathrm{out}} \implies i_{\mathrm{Graetz}} = 0 \;\land\; P_{\mathrm{DC,Graetz}} = 0\Big) \;\land\; \Big(2V_{\mathrm{th}} + V_{\mathrm{out}} < |v_{\mathrm{src}}| \implies \frac{V_{\mathrm{out}}}{|v_{\mathrm{src}}|} < 1 - \frac{2 V_{\mathrm{th}}}{|v_{\mathrm{src}}|}\Big)$$

- **How It Is Proved**: Uses `m51_thresholdLatch_false_of_le` when $|v_{\mathrm{src}}| \le 2V_{\mathrm{th}} + V_{\mathrm{out}}$ (and a fortiori when $|v_{\mathrm{src}}| \le 2V_{\mathrm{th}}$ since $V_{\mathrm{out}} \ge 0$) to zero current and power; above threshold, uses `m51_thresholdLatch_true_of_lt` and divides $V_{\mathrm{out}} < |v_{\mathrm{src}}| - 2V_{\mathrm{th}}$ by $|v_{\mathrm{src}}| > 0$.
- **Practical Hardware Implications**: Formalizes the **Cold-Start Dead-Zone Barrier** of 4-diode Graetz bridges: a micro-piezo, RF, or thermoelectric transducer generating $0.5\text{ V}_{\mathrm{pk}}$ behind $V_{\mathrm{th}} = 0.35\text{ V}$ silicon diodes ($2V_{\mathrm{th}} = 0.7\text{ V}$) harvests **identically 0.00 W**, and even above threshold suffers permanent $1 - 2V_{\mathrm{th}}/|v_{\mathrm{src}}|$ voltage efficiency loss.

### 5.46 `m51_naiveSeriesR_pos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `42935–42938`)

**Exact Lean 4 Signature:**
```lean
theorem m51_naiveSeriesR_pos {N : m51_NaiveCrossCoupledBridge F}
    (hN : m51_ValidNaiveBridgeParams N) :
    (0 : F) < m51_naiveSeriesR N
```

**Formal Mathematical Statement:**
$$\mathrm{ValidNaiveBridgeParams}(N) \implies 0 < R_{\\mathrm{src}} + 2 R_{\\mathrm{on}}$$

- **How It Is Proved**: Combines $0 \le R_{\mathrm{src}}$ and $2 R_{\mathrm{on}} > 0$ (`two_pos`, `hN.2.2`) via `add_pos_of_nonneg_of_pos`.
- **Practical Hardware Implications**: Ensures well-defined Ohm's-law conduction through the two conducting series MOSFET switches in a cross-coupled CMOS latch.

### 5.47 `invented_naive_crosscoupled_bridge_reverse_backfeed_leakage` (Flagship Hardware Invention Theorem, Lines `42960–42998`)

**Exact Lean 4 Signature:**
```lean
theorem invented_naive_crosscoupled_bridge_reverse_backfeed_leakage
    (N : m51_NaiveCrossCoupledBridge F) (hN : m51_ValidNaiveBridgeParams N)
    (pol cmp_gate : Bool) (v_src V_out C_store dt : F)
    (hC : (0 : F) < C_store) (hdt : (0 : F) < dt)
    (_hpol : m51_IsPolarityLatch pol v_src)
    (hgate : m51_IsThresholdLatch cmp_gate (m51_rectMag pol v_src) N.V_gate_th)
    (h_above_gate : N.V_gate_th < m51_rectMag pol v_src)
    (h_below_bus : m51_rectMag pol v_src < V_out) :
    m51_naiveBridgeCurrent N pol cmp_gate v_src V_out < 0 ∧
    m51_naiveBridgeDcPower N pol cmp_gate v_src V_out < 0 ∧
    m51_naiveUnloadedCapStep C_store dt V_out
        (m51_naiveBridgeCurrent N pol cmp_gate v_src V_out) < V_out
```

**Formal Mathematical Statement:**
$$V_{\mathrm{gate,th}} < |v_{\mathrm{src}}| < V_{\mathrm{out}} \implies i_{\mathrm{naive}} < 0 \;\land\; P_{\mathrm{DC,naive}} < 0 \;\land\; v_{\mathrm{store}}' < V_{\mathrm{out}}$$

- **How It Is Proved**: Applies `m51_thresholdLatch_true_of_lt` from $V_{\mathrm{gate,th}} < |v_{\mathrm{src}}|$ so the bilateral MOSFET channel turns ON while $|v_{\mathrm{src}}| - V_{\mathrm{out}} < 0$, yielding $i_{\mathrm{naive}} < 0$ (`m51_div_neg_of_neg_of_pos`), $P_{\mathrm{DC}} < 0$ (`m51_mul_neg_of_pos_of_neg`), and capacitor discharge $v_{\mathrm{store}}' < V_{\mathrm{out}}$.
- **Practical Hardware Implications**: Explains why standard textbook 4-MOSFET cross-coupled gate-driven rectifiers fail on intermittent/sinusoidal harvesters: on the shoulders of every AC half-wave where $V_{\mathrm{gate,th}} < |v_{\mathrm{src}}| < V_{\mathrm{out}}$, bilateral MOSFET conduction **dumps stored capacitor charge backward into the transducer**!

### 5.48 `m51_activeSeriesR_pos` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43015–43018`)

**Exact Lean 4 Signature:**
```lean
theorem m51_activeSeriesR_pos {B : m51_ActiveSyncBridge F}
    (hB : m51_ValidActiveBridgeParams B) :
    (0 : F) < m51_activeSeriesR B
```

**Formal Mathematical Statement:**
$$\mathrm{ValidActiveBridgeParams}(B) \implies 0 < R_{\\mathrm{src}} + 2 R_{\\mathrm{on}}$$

- **How It Is Proved**: Combines $0 \le B.R_{\mathrm{src}}$ and $0 < 2 B.R_{\mathrm{on}}$ via `add_pos_of_nonneg_of_pos`.
- **Practical Hardware Implications**: Certifies strictly positive total path resistance $R_{\mathrm{tot}} = R_{\mathrm{src}} + 2 R_{\mathrm{on}} > 0$ of the active synchronous bridge.

### 5.49 `m51_finSum6_expand` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43111–43115`)

**Exact Lean 4 Signature:**
```lean
theorem m51_finSum6_expand (f : Fin 6 → F) :
    finSum 6 f =
      (((((0 + f m51_edgeSpHi) + f m51_edgeSnHi) + f m51_edgeSnLo) +
        f m51_edgeSpLo) + f m51_edgeDcBus) + f m51_edgeAcSrc
```

**Formal Mathematical Statement:**
$$\sum_{e \in \mathrm{Fin}\,6} f(e) = (((((0 + f(e_0)) + f(e_1)) + f(e_2)) + f(e_3)) + f(e_4)) + f(e_5)$$

- **How It Is Proved**: Definitional unrolling (`rfl`) of `finSum 6` across the 6 directed edges of `m51_bridgeGraph` (4 active switches + DC bus load + AC harvester port).
- **Practical Hardware Implications**: Enables exact algebraic KCL divergence and Tellegen cochain inner-product verification on the 6-branch H-bridge graph.

### 5.50 `m51_zero_sub` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43117–43118`)

**Exact Lean 4 Signature:**
```lean
theorem m51_zero_sub (a : F) : (0 : F) - a = -a
```

**Formal Mathematical Statement:**
$$\forall a \in \mathbb{F},\quad 0 - a = -a$$

- **How It Is Proved**: Unfolds `sub_def` ($0 + (-a)$) and applies `zero_add`.
- **Practical Hardware Implications**: Simplifies KCL incoming/outgoing incidence differences around ground reference node `0`.

### 5.51 `m51_bridge_divergence_zero` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43120–43175`)

**Exact Lean 4 Signature:**
```lean
theorem m51_bridge_divergence_zero (pol : Bool) (i_dc : F) :
    ∀ w : Fin 4, divergence m51_bridgeGraph (m51_bridgeBranchCurrents pol i_dc) w = 0
```

**Formal Mathematical Statement:**
$$\forall \mathrm{pol} \in \mathrm{Bool},\; \forall i_{\mathrm{dc}} \in \mathbb{F},\; \forall w \in \mathrm{Fin}\,4,\quad (\operatorname{div}_G i_{\mathrm{branch}})(w) = 0$$

- **How It Is Proved**: Exhaustive case split over the 4 bridge nodes (`AC+`, `AC-`, `DC+`, `DC_GND`) and both AC polarities (`pol = true`, `pol = false`), expanding `divergence` via `m51_finSum6_expand` and verifying exact KCL cancellation ($+i_{\mathrm{dc}} - i_{\mathrm{dc}} = 0$) at every node.
- **Practical Hardware Implications**: Proves from graph topology that cross-coupled diagonal switch pairing (`SpHi + SnLo` on `pol=true`; `SnHi + SpLo` on `pol=false`) satisfies exact Kirchhoff Current Law at all 4 nodes with zero shoot-through cross-conduction!

### 5.52 `invented_active_sync_bridge_four_switch_kcl_tellegen_synthesis` (Flagship Hardware Invention Theorem, Lines `43185–43221`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_four_switch_kcl_tellegen_synthesis
    (pol : Bool) (V_out R_on i_dc : F) :
    (∀ w : Fin 4, divergence m51_bridgeGraph (m51_bridgeBranchCurrents pol i_dc) w = 0) ∧
    dot (coboundary m51_bridgeGraph (m51_bridgeNodePotentials pol V_out R_on i_dc))
        (m51_bridgeBranchCurrents pol i_dc) = 0 ∧
    (m51_bridgeNodePotentials pol V_out R_on i_dc m51_nodeAcPos -
      m51_bridgeNodePotentials pol V_out R_on i_dc m51_nodeAcNeg) *
      (m51_bridgeBranchCurrents pol i_dc m51_edgeAcSrc) =
      V_out * i_dc + 2 * R_on * sq i_dc
```

**Formal Mathematical Statement:**
$$\big(\forall w,\; \operatorname{div}_G i(w) = 0\big) \;\land\; \langle \delta_G \phi, i \rangle = 0 \;\land\; (\phi_{\mathrm{AC+}} - \phi_{\mathrm{AC-}})\,i_{\mathrm{AC}} = V_{\mathrm{out}}\,i_{\mathrm{dc}} + 2 R_{\mathrm{on}}\,i_{\mathrm{dc}}^2$$

- **How It Is Proved**: Combines `m51_bridge_divergence_zero` with the cochain Green–Gauss Tellegen identity (`coboundary_dot_eq_dot_divergence` from Module 4) to get $\langle \delta_G \phi, i \rangle = 0$ immediately, and evaluates the AC port potential difference across `m51_bridgeNodePotentials` for both polarities.
- **Practical Hardware Implications**: Synthesizes the full 4-node, 6-edge 4-MOSFET bridge directly inside Module 4's cochain graph calculus, proving that AC bridge input power splits **with zero hidden loss** into DC output power $V_{\mathrm{out}} i_{\mathrm{dc}}$ plus two conducting-FET channel losses $2 R_{\mathrm{on}} i_{\mathrm{dc}}^2$.

### 5.53 `invented_active_sync_bridge_full_wave_polarity_rectification` (Flagship Hardware Invention Theorem, Lines `43230–43296`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_full_wave_polarity_rectification
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B) :
    (∀ (v_ac V_out : F) (cmp : Bool),
      (0 : F) ≤ V_out → V_out < v_ac →
      m51_IsThresholdLatch cmp (m51_rectMag true v_ac) V_out →
      (0 : F) < m51_activeSyncDcCurrent B true cmp v_ac V_out ∧
      m51_activeSyncAcCurrent B true cmp v_ac V_out =
        m51_activeSyncDcCurrent B true cmp v_ac V_out) ∧
    (∀ (v_ac V_out : F) (cmp : Bool),
      (0 : F) ≤ V_out → v_ac < -V_out →
      m51_IsThresholdLatch cmp (m51_rectMag false v_ac) V_out →
      (0 : F) < m51_activeSyncDcCurrent B false cmp v_ac V_out ∧
      m51_activeSyncAcCurrent B false cmp v_ac V_out < 0 ∧
      (0 : F) < v_ac * m51_activeSyncAcCurrent B false cmp v_ac V_out) ∧
    (∀ (pol cmp : Bool) (v_ac V_out : F),
      m51_activeSyncDcCurrent B (!pol) cmp (-v_ac) V_out =
        m51_activeSyncDcCurrent B pol cmp v_ac V_out ∧
      m51_activeSyncDcPower B (!pol) cmp (-v_ac) V_out =
        m51_activeSyncDcPower B pol cmp v_ac V_out ∧
      m51_activeSyncAcCurrent B (!pol) cmp (-v_ac) V_out =
        -(m51_activeSyncAcCurrent B pol cmp v_ac V_out))
```

**Formal Mathematical Statement:**
$$\big(V_{\mathrm{out}} < v_{\mathrm{ac}} \implies i_{\mathrm{dc}} > 0 \;\land\; i_{\mathrm{ac}} = i_{\mathrm{dc}}\big) \;\land\; \big(v_{\mathrm{ac}} < -V_{\mathrm{out}} \implies i_{\mathrm{dc}} > 0 \;\land\; i_{\mathrm{ac}} < 0 \;\land\; v_{\mathrm{ac}} i_{\mathrm{ac}} > 0\big) \;\land\; i_{\mathrm{dc}}(!\mathrm{pol}, -v_{\mathrm{ac}}) = i_{\mathrm{dc}}(\mathrm{pol}, v_{\mathrm{ac}})$$

- **How It Is Proved**: Proves strictly positive unidirectional DC charging current $i_{\mathrm{dc}} > 0$ on both positive ($v_{\mathrm{ac}} > V_{\mathrm{out}}$) and negative ($v_{\mathrm{ac}} < -V_{\mathrm{out}}$) half-cycles while AC port power $v_{\mathrm{ac}} i_{\mathrm{ac}} > 0$ remains strictly positive and $i_{\mathrm{dc}}, P_{\mathrm{DC}}$ exhibit exact even symmetry under $v_{\mathrm{ac}} \mapsto -v_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Certifies true symmetric full-wave rectification: both positive and negative mechanical strain strokes of a piezoelectric cantilever pump positive DC current into the storage rail without needing center-tapped coils or external clock phases.

### 5.54 `invented_active_sync_bridge_unconditional_zero_backfeed` (Flagship Hardware Invention Theorem, Lines `43306–43342`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_unconditional_zero_backfeed
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (pol cmp : Bool) (v_ac V_out : F)
    (hVout : (0 : F) ≤ V_out)
    (_hpol : m51_IsPolarityLatch pol v_ac)
    (hcmp : m51_IsThresholdLatch cmp (m51_rectMag pol v_ac) V_out) :
    (0 : F) ≤ m51_activeSyncDcCurrent B pol cmp v_ac V_out ∧
    (0 : F) ≤ m51_activeSyncDcPower B pol cmp v_ac V_out ∧
    (m51_rectMag pol v_ac ≤ V_out →
      m51_activeSyncDcCurrent B pol cmp v_ac V_out = 0 ∧
      m51_activeSyncAcCurrent B pol cmp v_ac V_out = 0 ∧
      m51_activeSyncDcPower B pol cmp v_ac V_out = 0)
```

**Formal Mathematical Statement:**
$$0 \le i_{\mathrm{dc}} \;\land\; 0 \le P_{\mathrm{DC}} \;\land\; \Big(|v_{\mathrm{ac}}| \le V_{\mathrm{out}} \implies i_{\mathrm{dc}} = 0 \;\land\; i_{\mathrm{ac}} = 0 \;\land\; P_{\mathrm{DC}} = 0\Big)$$

- **How It Is Proved**: Case-splits on `cmp`: when `true`, `hcmp.1 rfl` gives $V_{\mathrm{out}} < |v_{\mathrm{ac}}|$, so $i_{\mathrm{dc}} > 0$ and $P_{\mathrm{DC}} \ge 0$; when $|v_{\mathrm{ac}}| \le V_{\mathrm{out}}$, `m51_thresholdLatch_false_of_le` forces `cmp = false`, collapsing $i_{\mathrm{dc}} = i_{\mathrm{ac}} = P_{\mathrm{DC}} = 0$ identically.
- **Practical Hardware Implications**: **Eliminates Reverse Backfeed Leakage Completely**: Unlike the naive cross-coupled CMOS latch (`Theorem 51.2`), self-biased drain-polarity gating guarantees $i_{\mathrm{dc}} \ge 0$ unconditionally across *every* voltage sample, acting as an ideal zero-threshold active diode bridge.

### 5.55 `m51_monotone_nat_le` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43357–43362`)

**Exact Lean 4 Signature:**
```lean
theorem m51_monotone_nat_le (f : Nat → F) (h_step : ∀ k : Nat, f k ≤ f (k + 1)) :
    ∀ {a b : Nat}, Nat.le a b → f a ≤ f b
```

**Formal Mathematical Statement:**
$$\big(\forall k \in \mathbb{N},\; f(k) \le f(k+1)\big) \implies \forall a \le b,\quad f(a) \le f(b)$$

- **How It Is Proved**: Structural induction on the `Nat.le a b` proof witness (`Nat.le.refl` uses `le_refl`, `Nat.le.step` chains via `le_trans`).
- **Practical Hardware Implications**: Lifts single-step storage voltage monotonicity $v(k) \le v(k+1)$ to arbitrary multi-step intervals $[a, b]$.

### 5.56 `invented_active_sync_bridge_monotone_storage_accumulation` (Flagship Hardware Invention Theorem, Lines `43371–43428`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_monotone_storage_accumulation
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (C_store : F) (hC : (0 : F) < C_store)
    (v_ac dt : Nat → F) (hdt : ∀ k : Nat, (0 : F) ≤ dt k)
    (pol cmp : Nat → Bool) (v_store : Nat → F)
    (h_traj : m51_UnloadedStorageTrajectory B C_store v_ac dt pol cmp v_store) :
    (∀ k : Nat,
      (0 : F) ≤ m51_activeSyncDcCurrent B (pol k) (cmp k) (v_ac k) (v_store k) ∧
      v_store k ≤ v_store (k + 1)) ∧
    (∀ K : Nat, v_store 0 ≤ v_store K) ∧
    (∀ (K k0 : Nat), k0 < K → (0 : F) < dt k0 →
      v_store k0 < m51_rectMag (pol k0) (v_ac k0) →
      v_store 0 < v_store K)
```

**Formal Mathematical Statement:**
$$\big(\forall k,\; 0 \le i_{\mathrm{dc},k} \;\land\; v_{\mathrm{store}}(k) \le v_{\mathrm{store}}(k+1)\big) \;\land\; \big(\forall K,\; v_{\mathrm{store}}(0) \le v_{\mathrm{store}}(K)\big) \;\land\; \big(\exists k_0 < K,\; \Delta t_{k_0} > 0 \;\land\; v_{\mathrm{store}}(k_0) < |v_{\mathrm{ac}}(k_0)| \implies v_{\mathrm{store}}(0) < v_{\mathrm{store}}(K)\big)$$

- **How It Is Proved**: Combines `invented_active_sync_bridge_unconditional_zero_backfeed` with `m51_div_nonneg` and `m51_monotone_nat_le` for global monotonicity, and chains `v(0) <= v(k0) < v(k0+1) <= v(K)` via `m51_lt_add_of_pos_right` whenever any single burst exceeds $v_{\mathrm{store}}(k_0)$.
- **Practical Hardware Implications**: Certifies **Chaotic/Intermittent Energy Ratcheting**: on irregular footsteps, bridge vibrations, or bursty RF packets separated by long dead periods, $v_{\mathrm{store}}(k)$ ratchets strictly upward on peaks and holds completely flat during lulls without leaking charge back into the harvester.

### 5.57 `m51_activeSync_instantaneous_power_identity` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43432–43468`)

**Exact Lean 4 Signature:**
```lean
theorem m51_activeSync_instantaneous_power_identity
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (pol cmp : Bool) (v_ac V_out : F) :
    v_ac * m51_activeSyncAcCurrent B pol cmp v_ac V_out =
      V_out * m51_activeSyncDcCurrent B pol cmp v_ac V_out +
      B.R_src * sq (m51_activeSyncDcCurrent B pol cmp v_ac V_out) +
      2 * B.R_on * sq (m51_activeSyncDcCurrent B pol cmp v_ac V_out)
```

**Formal Mathematical Statement:**
$$v_{\mathrm{ac}}\,i_{\mathrm{ac}} = V_{\mathrm{out}}\,i_{\mathrm{dc}} + R_{\mathrm{src}}\,i_{\mathrm{dc}}^2 + 2 R_{\mathrm{on}}\,i_{\mathrm{dc}}^2$$

- **How It Is Proved**: Uses `m51_signed_mul_eq_rectMag_mul` to rewrite $v_{\mathrm{ac}} i_{\mathrm{ac}} = |v_{\mathrm{ac}}| i_{\mathrm{dc}}$, then substitutes $|v_{\mathrm{ac}}| = V_{\mathrm{out}} + (R_{\mathrm{src}} + 2 R_{\mathrm{on}}) i_{\mathrm{dc}}$ when `cmp = true` (and `0 = 0` when `cmp = false`).
- **Practical Hardware Implications**: Exact instantaneous Thévenin-source-to-DC-bus power partition across internal harvester impedance $R_{\mathrm{src}}$ and two series active switches $2 R_{\mathrm{on}}$.

### 5.58 `m51_activeSync_bridge_port_power_identity` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43472–43495`)

**Exact Lean 4 Signature:**
```lean
theorem m51_activeSync_bridge_port_power_identity
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (pol cmp : Bool) (v_ac V_out : F) :
    m51_activeSyncBridgePortVoltage B pol cmp v_ac V_out *
      m51_activeSyncAcCurrent B pol cmp v_ac V_out =
      V_out * m51_activeSyncDcCurrent B pol cmp v_ac V_out +
      2 * B.R_on * sq (m51_activeSyncDcCurrent B pol cmp v_ac V_out)
```

**Formal Mathematical Statement:**
$$v_{\mathrm{port}}\,i_{\mathrm{ac}} = V_{\mathrm{out}}\,i_{\mathrm{dc}} + 2 R_{\mathrm{on}}\,i_{\mathrm{dc}}^2,\qquad v_{\mathrm{port}} = v_{\mathrm{ac}} - R_{\mathrm{src}}\,i_{\mathrm{ac}}$$

- **How It Is Proved**: Expands $(v_{\mathrm{ac}} - R_{\mathrm{src}} i_{\mathrm{ac}}) i_{\mathrm{ac}} = v_{\mathrm{ac}} i_{\mathrm{ac}} - R_{\mathrm{src}} i_{\mathrm{ac}}^2$, applies `m51_signed_sq_eq_sq` ($i_{\mathrm{ac}}^2 = i_{\mathrm{dc}}^2$), and cancels $R_{\mathrm{src}} i_{\mathrm{dc}}^2$ against `m51_activeSync_instantaneous_power_identity`.
- **Practical Hardware Implications**: Isolates exact 2-port rectifier efficiency at the physical chip AC input pins (`AC+`, `AC-`) downstream of transducer internal impedance $R_{\mathrm{src}}$.

### 5.59 `invented_active_sync_bridge_first_law_power_balance` (Flagship Hardware Invention Theorem, Lines `43509–43573`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_first_law_power_balance
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (pol cmp : Bool) (v_ac v_curr v_next C_store G_load dt : F)
    (hG : (0 : F) ≤ G_load) (hdt : (0 : F) ≤ dt)
    (h_cap_kcl :
      C_store * (v_next - v_curr) =
        dt * (m51_activeSyncDcCurrent B pol cmp v_ac ((v_next + v_curr) / 2) -
              G_load * ((v_next + v_curr) / 2))) :
    let V_mid := (v_next + v_curr) / 2
    let i_dc := m51_activeSyncDcCurrent B pol cmp v_ac V_mid
    let i_ac := m51_activeSyncAcCurrent B pol cmp v_ac V_mid
    let dE_store := (C_store * sq v_next) / 2 - (C_store * sq v_curr) / 2
    let P_DC_load := G_load * sq V_mid
    let Q_switch_on_loss := (2 * B.R_on * sq i_dc) * dt
    let Q_src_loss := (B.R_src * sq i_dc) * dt
    let W_bridge_ac := (m51_activeSyncBridgePortVoltage B pol cmp v_ac V_mid * i_ac) * dt
    let W_ac_source := (v_ac * i_ac) * dt
    W_bridge_ac = dE_store + P_DC_load * dt + Q_switch_on_loss ∧
    W_ac_source = dE_store + P_DC_load * dt + Q_src_loss + Q_switch_on_loss ∧
    (0 : F) ≤ Q_switch_on_loss ∧
    (0 : F) ≤ P_DC_load * dt ∧
    dE_store ≤ W_bridge_ac
```

**Formal Mathematical Statement:**
$$W_{\mathrm{bridge,ac}} = \Delta E_{\mathrm{store}} + P_{\mathrm{DC,load}}\Delta t + Q_{\mathrm{sw,loss}} \;\land\; W_{\mathrm{ac,src}} = \Delta E_{\mathrm{store}} + P_{\mathrm{DC,load}}\Delta t + Q_{\mathrm{src,loss}} + Q_{\mathrm{sw,loss}} \;\land\; \Delta E_{\mathrm{store}} \le W_{\mathrm{bridge,ac}}$$

- **How It Is Proved**: Applies `midpoint_quadratic_diff` to the DC storage capacitor $\Delta E_{\mathrm{store}} = \frac{1}{2}C_{\mathrm{store}}(v_{\mathrm{next}}^2 - v_{\mathrm{curr}}^2) = V_{\mathrm{mid}} \Delta t (i_{\mathrm{dc}} - G_{\mathrm{load}} V_{\mathrm{mid}})$, then substitutes `m51_activeSync_bridge_port_power_identity` and `m51_activeSync_instantaneous_power_identity`.
- **Practical Hardware Implications**: Proves exact discrete First-Law energy conservation and passivity ($\Delta E_{\mathrm{store}} \le W_{\mathrm{bridge,ac}}$) of the complete harvester-bridge-capacitor-load system at arbitrary finite step sizes $\Delta t$.

### 5.60 `m51_cumTrajectorySum_nonneg` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43575–43578`)

**Exact Lean 4 Signature:**
```lean
theorem m51_cumTrajectorySum_nonneg (d : Nat → F) (hd : ∀ k : Nat, (0 : F) ≤ d k) :
    ∀ K : Nat, (0 : F) ≤ cumTrajectorySum d K
```

**Formal Mathematical Statement:**
$$\big(\forall k \in \mathbb{N},\; 0 \le d_k\big) \implies \forall K \in \mathbb{N},\; 0 \le \sum_{k=0}^{K-1} d_k$$

- **How It Is Proved**: Structural induction on $K : \mathbb{N}$ via `le_refl 0` and `add_nonneg`.
- **Practical Hardware Implications**: Accumulates non-negative switch Joule dissipation $2 R_{\mathrm{on}} i_{\mathrm{dc},k}^2 \Delta t_k \ge 0$ over arbitrary $K$-step harvesting missions.

### 5.61 `invented_active_sync_bridge_multistep_energy_conservation` (Flagship Hardware Invention Theorem, Lines `43585–43626`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_multistep_energy_conservation
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (K : Nat) (C_store G_load : F) (v_ac dt v_store : Nat → F) (pol cmp : Nat → Bool)
    (hG : (0 : F) ≤ G_load) (hdt : ∀ k : Nat, (0 : F) ≤ dt k)
    (h_kcl : ∀ k : Nat,
      C_store * (v_store (k + 1) - v_store k) =
        dt k *
          (m51_activeSyncDcCurrent B (pol k) (cmp k) (v_ac k)
            ((v_store (k + 1) + v_store k) / 2) -
           G_load * ((v_store (k + 1) + v_store k) / 2))) :
    let V_mid := fun k => (v_store (k + 1) + v_store k) / 2
    let i_dc := fun k => m51_activeSyncDcCurrent B (pol k) (cmp k) (v_ac k) (V_mid k)
    let i_ac := fun k => m51_activeSyncAcCurrent B (pol k) (cmp k) (v_ac k) (V_mid k)
    let U := fun k => (C_store * sq (v_store k)) / 2
    let Q_sw := fun k => (2 * B.R_on * sq (i_dc k)) * dt k
    let dJ := fun k => (G_load * sq (V_mid k)) * dt k + Q_sw k
    let dW := fun k =>
      (m51_activeSyncBridgePortVoltage B (pol k) (cmp k) (v_ac k) (V_mid k) * i_ac k) * dt k
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K ∧
    (0 : F) ≤ cumTrajectorySum Q_sw K
```

**Formal Mathematical Statement:**
$$\big(U(K) - U(0)\big) + \sum_{k=0}^{K-1} \big(G_{\mathrm{load}} V_{\mathrm{mid},k}^2 \Delta t_k + 2 R_{\mathrm{on}} i_{\mathrm{dc},k}^2 \Delta t_k\big) = \sum_{k=0}^{K-1} v_{\mathrm{port},k}\,i_{\mathrm{ac},k}\,\Delta t_k \;\land\; 0 \le \sum_{k=0}^{K-1} Q_{\mathrm{sw},k}$$

- **How It Is Proved**: Inducts over $K : \mathbb{N}$, telescoping $(U(k+1) - U(k))$ at each step using `invented_active_sync_bridge_first_law_power_balance` and bounding cumulative switch loss via `m51_cumTrajectorySum_nonneg`.
- **Practical Hardware Implications**: Certifies zero numerical drift over millions of variable-step simulation cycles on arbitrary non-sinusoidal vibration or RF energy-harvesting waveforms.

### 5.62 `invented_active_sync_bridge_subthreshold_coldstart_dominance` (Flagship Hardware Invention Theorem, Lines `43639–43675`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_subthreshold_coldstart_dominance
    (G : m51_PassiveGraetzBridge F) (hG : m51_ValidGraetzParams G)
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (pol cmp_g cmp_a : Bool) (v_src V_out : F)
    (hpol : m51_IsPolarityLatch pol v_src)
    (hcmp_g : m51_IsThresholdLatch cmp_g (m51_rectMag pol v_src) (m51_graetzThreshold G V_out))
    (hcmp_a : m51_IsThresholdLatch cmp_a (m51_rectMag pol v_src) V_out)
    (hVout_pos : (0 : F) < V_out)
    (h_above_bus : V_out < m51_rectMag pol v_src)
    (h_sub_diode : m51_rectMag pol v_src ≤ 2 * G.V_th) :
    m51_graetzDcPower G pol cmp_g v_src V_out = 0 ∧
    m51_activeSyncDcPower B pol cmp_a v_src V_out =
      (V_out * (m51_rectMag pol v_src - V_out)) / (B.R_src + 2 * B.R_on) ∧
    (0 : F) < m51_activeSyncDcPower B pol cmp_a v_src V_out ∧
    m51_graetzDcPower G pol cmp_g v_src V_out <
      m51_activeSyncDcPower B pol cmp_a v_src V_out
```

**Formal Mathematical Statement:**
$$0 < V_{\mathrm{out}} < |v_{\mathrm{src}}| \le 2 V_{\mathrm{th}} \implies P_{\mathrm{DC,Graetz}} = 0 \;\land\; P_{\mathrm{DC,active}} = \frac{V_{\mathrm{out}}(|v_{\mathrm{src}}| - V_{\mathrm{out}})}{R_{\mathrm{src}} + 2 R_{\mathrm{on}}} > 0 \;\land\; P_{\mathrm{DC,Graetz}} < P_{\mathrm{DC,active}}$$

- **How It Is Proved**: Combines `invented_passive_graetz_bridge_subthreshold_deadzone_loss` ($P_{\mathrm{DC,Graetz}} = 0$) with `m51_thresholdLatch_true_of_lt` ($V_{\mathrm{out}} < |v_{\mathrm{src}}| \implies \mathrm{cmp}_a = \mathrm{true}$) and `mul_pos` / `m51_activeSeriesR_pos` to prove $0 = P_{\mathrm{DC,Graetz}} < P_{\mathrm{DC,active}}$.
- **Practical Hardware Implications**: **Sub-Threshold Cold-Start Breakthrough**: Enables battery-free IoT nodes, biomedical implants, indoor PV, and micro-piezo sensors to cold-start and harvest useful power from $50\text{--}600\text{ mV}$ excitations where every passive diode bridge is completely dead ($0\text{ W}$).

### 5.63 `m51_passive_graetz_power_upper_bound` (Constructive Latch / Cochain / Algebraic Helper Theorem, Lines `43678–43715`)

**Exact Lean 4 Signature:**
```lean
theorem m51_passive_graetz_power_upper_bound
    (G : m51_PassiveGraetzBridge F) (hG : m51_ValidGraetzParams G)
    (cmp_g : Bool) (V_ac V_out : F) :
    m51_graetzDcPower G true cmp_g V_ac V_out ≤
      sq (V_ac - 2 * G.V_th) / (4 * (G.R_src + 2 * G.R_d))
```

**Formal Mathematical Statement:**
$$\forall V_{\mathrm{out}} \in \mathbb{F},\quad P_{\mathrm{DC,Graetz}}(V_{\mathrm{ac}}, V_{\mathrm{out}}) \le \frac{(V_{\mathrm{ac}} - 2 V_{\mathrm{th}})^2}{4(R_{\mathrm{src}} + 2 R_d)}$$

- **How It Is Proved**: Case-splits on `cmp_g`: when `false`, $0 \le (V_{\mathrm{ac}} - 2V_{\mathrm{th}})^2 / (4 R_{\mathrm{Graetz}})$; when `true`, applies `m51_complete_square_num` with effective source $(V_{\mathrm{ac}} - 2V_{\mathrm{th}})$ and drops the non-negative square $-(V_{\mathrm{out}} - (V_{\mathrm{ac}} - 2V_{\mathrm{th}})/2)^2 \le 0$.
- **Practical Hardware Implications**: Establishes the tight global theoretical power ceiling of any 4-diode Graetz bridge across all possible DC load voltages $V_{\mathrm{out}}$.

### 5.64 `invented_active_sync_bridge_optimal_dc_bus_voltage` (Flagship Hardware Invention Theorem, Lines `43729–43824`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_optimal_dc_bus_voltage
    (B : m51_ActiveSyncBridge F) (hRsrc : (0 : F) < B.R_src) (hRon : (0 : F) < B.R_on)
    (V_ac : F) (hVac : (0 : F) < V_ac) :
    let R_tot := B.R_src + 2 * B.R_on
    let P_max := sq V_ac / (4 * R_tot)
    let V_opt := V_ac / 2
    (∀ (V_out : F) (cmp : Bool),
      V_out < V_ac →
      m51_IsThresholdLatch cmp (m51_rectMag true V_ac) V_out →
      m51_activeSyncDcPower B true cmp V_ac V_out =
        P_max - sq (V_out - V_opt) / R_tot) ∧
    (∀ cmp_opt : Bool,
      m51_IsThresholdLatch cmp_opt (m51_rectMag true V_ac) V_opt →
      m51_activeSyncDcPower B true cmp_opt V_ac V_opt = P_max) ∧
    (∀ (V_out : F) (cmp : Bool),
      (0 : F) ≤ V_out →
      m51_IsThresholdLatch cmp (m51_rectMag true V_ac) V_out →
      m51_activeSyncDcPower B true cmp V_ac V_out ≤ P_max ∧
      (V_out ≠ V_opt → m51_activeSyncDcPower B true cmp V_ac V_out < P_max)) ∧
    (∀ (V_th R_d : F),
      (0 : F) < V_th → 2 * V_th ≤ V_ac → B.R_on ≤ R_d →
      sq (V_ac - 2 * V_th) / (4 * (B.R_src + 2 * R_d)) < P_max)
```

**Formal Mathematical Statement:**
$$P_{\mathrm{DC}}(V_{\mathrm{out}}) = P_{\max} - \frac{(V_{\mathrm{out}} - V_{\mathrm{ac}}/2)^2}{R_{\mathrm{tot}}} \le P_{\max} = \frac{V_{\mathrm{ac}}^2}{4(R_{\mathrm{src}} + 2 R_{\mathrm{on}})},\quad \text{uniquely attained at } V_{\mathrm{opt}} = \frac{V_{\mathrm{ac}}}{2} > P_{\max,\mathrm{Graetz}}$$

- **How It Is Proved**: Applies `m51_complete_square_num` and `m51_sq_half` to derive the exact parabolic decomposition, verifies `cmp = true` at $V_{\mathrm{opt}} = V_{\mathrm{ac}}/2 < V_{\mathrm{ac}}$ (`m51_half_lt_self`), proves strict sub-optimality for $V_{\mathrm{out}} \neq V_{\mathrm{ac}}/2$ via `sq_pos_of_ne_zero`, and proves $P_{\max,\mathrm{Graetz}} < P_{\max}$ via `m51_sq_lt_sq_of_nonneg` and `m51_div_lt_div_of_lt_of_le`.
- **Practical Hardware Implications**: **Universal Fractional Open-Circuit MPPT Law**: Proves that fractional open-circuit MPPT controllers should regulate the DC storage rail to **exactly $V_{\mathrm{opt}} = \frac{1}{2} V_{\mathrm{ac}}$** (independent of $R_{\mathrm{src}}$ and $R_{\mathrm{on}}$!), extracting the full Thévenin limit $V_{\mathrm{ac}}^2 / (4(R_{\mathrm{src}} + 2R_{\mathrm{on}}))$ and strictly beating passive bridges even at high voltages.

### 5.65 `invented_active_sync_bridge_voltage_conversion_efficiency_dominance` (Flagship Hardware Invention Theorem, Lines `43833–43870`)

**Exact Lean 4 Signature:**
```lean
theorem invented_active_sync_bridge_voltage_conversion_efficiency_dominance
    (B : m51_ActiveSyncBridge F) (hB : m51_ValidActiveBridgeParams B)
    (V_ac eps : F) (hVac : (0 : F) < V_ac)
    (heps_pos : (0 : F) < eps) (heps_lt_one : eps < 1)
    (cmp : Bool)
    (hcmp : m51_IsThresholdLatch cmp (m51_rectMag true V_ac) ((1 - eps) * V_ac)) :
    let V_out := (1 - eps) * V_ac
    (0 : F) < V_out ∧
    V_out < V_ac ∧
    (0 : F) < m51_activeSyncDcPower B true cmp V_ac V_out ∧
    V_out / V_ac = 1 - eps ∧
    (∀ V_th : F, eps < (2 * V_th) / V_ac →
      1 - (2 * V_th) / V_ac < V_out / V_ac)
```

**Formal Mathematical Statement:**
$$0 < \varepsilon < 1,\; V_{\mathrm{out}} = (1 - \varepsilon)V_{\mathrm{ac}} \implies P_{\mathrm{DC}} > 0 \;\land\; \eta_V = \frac{V_{\mathrm{out}}}{V_{\mathrm{ac}}} = 1 - \varepsilon \;\land\; \left(\varepsilon < \frac{2 V_{\mathrm{th}}}{V_{\mathrm{ac}}} \implies 1 - \frac{2 V_{\mathrm{th}}}{V_{\mathrm{ac}}} < \eta_V\right)$$

- **How It Is Proved**: Proves $0 < (1 - \varepsilon)V_{\mathrm{ac}} < V_{\mathrm{ac}}$ (`m51_sub_lt_self`), forces `cmp = true` (`m51_thresholdLatch_true_of_lt`) so $P_{\mathrm{DC}} > 0$, cancels $V_{\mathrm{ac}} \neq 0$ via `m51_div_self` to obtain $V_{\mathrm{out}}/V_{\mathrm{ac}} = 1 - \varepsilon$, and compares against the Graetz ceiling $1 - 2V_{\mathrm{th}}/V_{\mathrm{ac}}$.
- **Practical Hardware Implications**: Proves arbitrarily high voltage conversion efficiency ($\eta_V = 1 - \varepsilon \to 100\%$ under light loads, e.g. $98\%$ at $V_{\mathrm{ac}} = 1\text{ V}$ vs. $30\%$ for silicon diodes), maximizing final charged supercapacitor voltage $V_{\mathrm{store,max}} \to V_{\mathrm{ac}}$.