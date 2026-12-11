/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryRuledFrequency
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryUniversalSurface
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The square-centre rows in the standard residue-field coordinates.
Only the nonzero residual cube on a nonproportional ruling can require
an additional sum estimate. No estimate on a geometric grid of finite
field points is transferred by a nonrational change of variables. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The two-dimensional sum still needed for a nonzero residual cube.
The phase and all deletions are explicit functions of the two parameters. -/
@[expose] def SquareCentreRuledSumBound (k : Type) [Field k] [Fintype k] (κ : k) (A : ℝ) : Prop :=
  ∀ (a μ δ m d e : k), δ≠0 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
    ‖∑ y : k, ∑ s : k, if squareCentreChartOpen μ δ s y then
      ψ (squareCentrePhase a μ δ κ m d e s y) else 0‖ ≤ A*residueSize k

/-- The sharper size is needed only when the two ruling coefficients
are nonzero. The other ruling has one fewer base parameter. -/
@[expose] def SquareCentreOpenSumBound (k : Type) [Field k] [Fintype k] (κ : k) (A : ℝ) : Prop :=
  ∀ (a μ δ m d e : k), μ≠0 → δ≠0 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
    ‖∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then
      ψ (squareCentrePhase a μ δ κ m d e s y) else 0‖≤A*residueSize k

theorem SquareCentreRuledSumBound.onOpen {k : Type} [Field k] [Fintype k] {κ : k} {A : ℝ}
    (h : SquareCentreRuledSumBound k κ A) : SquareCentreOpenSumBound k κ A :=
  fun a μ δ m d e _ ↦ h a μ δ m d e

private theorem squareScale (q C : ℝ) (large : 1≤q) (big : 10≤C) :
    C*q≤C*q^(3/2:ℝ) ∧ q*(8+2*Real.sqrt q)≤C*q^(3/2:ℝ) := by
  have pos : 0<q := zero_lt_one.trans_le large
  have sq := Real.one_le_sqrt.mpr large
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add pos,Real.rpow_one,←Real.sqrt_eq_rpow]
  constructor
  · exact le_mul_of_one_le_right (mul_nonneg (by linarith) pos.le) sq |>.trans_eq (mul_assoc ..)
  calc
    _ ≤ q*(10*Real.sqrt q) := mul_le_mul_of_nonneg_left (by linarith) pos.le
    _ = 10*(q*Real.sqrt q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right big (mul_nonneg pos.le (Real.sqrt_nonneg _))

/-- Uniform supports on the original sixteen model parameters for every
two-dimensional fibre. They may be fixed before the additive character. -/
theorem fiveTernary_squareCentre_surfaceSupports_onOpen : ∃ b,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] (κ : k), ∃ S₃ S₄ : Set (Vec (Alg k) 16),
      complexity S₃ b ∧ codimAtLeast S₃ 4 ∧ complexity S₄ b ∧ codimAtLeast S₄ 6 ∧
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ x,H.mapValue x=ternarySquareCentreMap x) → (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      (∀ x,eval x H.residual=κ*(x 2)^3) → ∀ A : ℝ, (κ≠0 → SquareCentreOpenSumBound k κ A) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠3 → ∀ (p : Vec k 3) (v c : Vec k 5) (l : Vec k 3),
        let φ := algebraMap k (Alg k)
        let u := Fin.append (Fin.append p v) (Fin.append c l)
        let T := ‖twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)‖
        affineDim (twoEndpointFiber M (extendVec φ p) (extendVec φ v))=2 → ¬geomGrid S₄ u →
        T≤max 10 A*residueSize k^(3/2:ℝ) ∧ (¬geomGrid S₃ u → T≤max 10 A*residueSize k) := by
  obtain ⟨a,axis⟩ := fiveTernary_axis_traceStrata
  obtain ⟨b,prop⟩ := fiveTernary_proportional_support
  obtain ⟨r,base⟩ := fiveTernary_proportionalBase_support
  obtain ⟨d,other⟩ := fiveTernary_nonproportional_zeroSupport
  obtain ⟨t,zeroMu⟩ := fiveTernary_squareCentre_zeroMuSupport
  let B := (a+r+t)+(a+2*(b+b+d))
  refine ⟨B,?_⟩
  intro k _ _ _ κ
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨V,W,cv,dv,cw,dw,axisSum⟩ := axis k κ
  obtain ⟨Z,cz,dz,atZeroMu⟩ := zeroMu k
  let E (i : Fin 2) := (squareProportionalSupport false (φ κ) i ∪ squareProportionalSupport true (φ κ) i) ∪
    squareNonproportionalSupport K i
  have ce (i : Fin 2) : complexity (E i) (b+b+d) := complexity_union_add
    (complexity_union_add (prop K false (φ κ) i).1 (prop K true (φ κ) i).1) (other K i).1
  have de (i : Fin 2) : codimAtLeast (E i) 6 := codimAtLeast_union
    (codimAtLeast_union (prop K false (φ κ) i).2 (prop K true (φ κ) i).2) (other K i).2
  let S₃ := (V ∪ Set.range (proportionalBaseMap (R:=K))) ∪ Z
  let S₄ := W ∪ (E 0 ∪ E 1)
  refine ⟨S₃,S₄,(complexity_union_add (complexity_union_add cv (base K).1) cz).enlarge (by dsimp [B];omega),
    codimAtLeast_union (codimAtLeast_union dv (base K).2) dz,
    (complexity_union_add cw (complexity_union_add (ce 0) (ce 1))).enlarge (by dsimp [B];omega),
    codimAtLeast_union dw (codimAtLeast_union (de 0) (de 1)),?_⟩
  intro H M defined model geometricModel res A ruled ψ nt p3 p v c l
  dsimp only
  intro dim off
  let q := residueSize k
  let C := max 10 A
  let w := Fin.append c l
  let u := Fin.append (Fin.append p v) w
  let T := ‖twoEndpointTrace H M ψ (Fin.append p v) w‖
  have tq : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have qp : 0≤q := zero_le_one.trans tq
  have cb : 10≤C := le_max_left .. 
  have scale := squareScale q C tq cb
  have small (h : T≤C*q) : T≤C*q^(3/2:ℝ) ∧ (¬geomGrid S₃ u → T≤C*q) := ⟨h.trans scale.1,fun _ ↦ h⟩
  have outsideChart (i : Fin 2) : ¬geomGrid (E i) u := by
    intro h
    apply off
    right
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
  by_cases active : p 0≠0 ∨ p 1≠0
  · obtain ⟨μ,δ,eq⟩ := fiveTernary_rationalRuledFrequency M geometricModel p v active dim.ge
    subst v
    by_cases zero : δ=0
    · subst δ
      have outside (t : Bool) (i : Fin 2) : ¬geomGrid (squareProportionalSupport t (φ κ) i) u := by
        intro h
        apply outsideChart i
        left
        cases t
        · exact Or.inl h
        · exact Or.inr h
      have h := (fiveTernary_proportional_geometric_bound p3 H M defined model κ res p active μ c l ψ nt outside).1
      refine ⟨h.trans scale.2,fun miss ↦ (miss (Or.inl (Or.inr (fiveTernary_proportionalBase_mem φ p μ w)))).elim⟩
    · by_cases nz : κ=0
      · have vanish (x) : eval x H.residual=0 := by simp [res,nz]
        have outside (i : Fin 2) : ¬geomGrid (squareNonproportionalSupport K i) u := fun h ↦ outsideChart i (Or.inr h)
        exact small ((fiveTernary_nonproportional_geometric_bound H M defined model vanish p active μ δ zero c l ψ nt outside).trans
          (mul_le_mul_of_nonneg_right (by linarith : 8≤C) qp))
      · by_cases quartic : μ=0
        · subst μ
          have h := (fiveTernary_squareCentre_trace_bounds H M defined model κ res p active 0 δ zero c l ψ nt).2 nz
          refine ⟨h.trans ((mul_le_mul_of_nonneg_left (by linarith : 3+2*Real.sqrt q≤8+2*Real.sqrt q) qp).trans scale.2),
            fun miss ↦ (miss (Or.inr (atZeroMu p δ w))).elim⟩
        apply small
        dsimp only [T,w]
        rw [fiveTernary_squareCentre_trace H M defined model κ res p active μ δ zero c l ψ]
        exact (ruled nz _ _ _ _ _ _ quartic zero ψ nt).trans (mul_le_mul_of_nonneg_right (le_max_right ..) qp)
  · push Not at active
    have axial : p=squareAxis (p 2) := funext fun i ↦ by fin_cases i <;> first | exact active.1 | exact active.2 | rfl
    have h := axisSum H M defined model res ψ nt p3 (p 2) v c l
    rw [←axial] at h
    have outside : ¬geomGrid W u := fun inside ↦ off (Or.inl inside)
    refine ⟨(h.2.2 outside).trans ((mul_le_mul_of_nonneg_left (by linarith) qp).trans scale.2),?_⟩
    intro miss
    have z := h.1 (fun inside ↦ miss (Or.inl (Or.inl inside)))
    rw [z,norm_zero]
    exact mul_nonneg (by linarith) qp

/-- Elementary point counts on all fibres, together with the preceding
surface estimates, supply the normalized four-row estimate uniformly
in a standard frame. In particular the zero cube has no remaining input. -/
theorem fiveTernary_squareCentre_traceRows_onOpen (A : ℝ) :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (κ : k)
      (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ x,H.mapValue x=ternarySquareCentreMap x) → (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      (∀ x,eval x H.residual=κ*(x 2)^3) → (κ≠0 → SquareCentreOpenSumBound k κ A) →
      ∀ ψ : AddChar k ℂ, ψ≠1 → ringChar k≠3 → ∀ D : Vec k (8+8) → ℂ,
        (∀ u,‖D u‖≤residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
        rows D fiveTernaryNonoppositeTable b C := by
  obtain ⟨s,surfaces⟩ := fiveTernary_squareCentre_surfaceSupports_onOpen
  obtain ⟨b,rows⟩ := fiveTernary_traceRows_of_supports s
  obtain ⟨n,fibres⟩ := twoEndpointFamily_complexity 3 5
  obtain ⟨c,grid⟩ := finiteFieldConstructible_count n 5
  let C := max (max 10 A) c
  have pos : 0<C := (by norm_num : (0:ℝ)<10).trans_le ((le_max_left ..).trans (le_max_left ..))
  refine ⟨C,b,pos,?_⟩
  intro k _ _ _ κ H M defined model geometricModel res ruled ψ nt p3
  obtain ⟨V,W,cv,dv,cw,dw,surface⟩ := surfaces k κ
  apply rows k H M ψ C pos V W cv dv cw dw
  intro z w
  let φ := algebraMap k (Alg k)
  let y := extendVec φ z
  let X := twoEndpointFiber M (front y) (back y)
  let q := residueSize k
  have qn : 0≤q := Nat.cast_nonneg _
  have cx : complexity X n := by simpa only [endpointFamily_fibre] using (fibres _ M).fibre y
  constructor
  · intro j dim
    have count := (grid k X j cx (dimAtMost_of_affineDim_le _ dim.le)).2
    exact ((endpointPhaseSum_le_card ..).trans count).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qn _))
  · intro dim off
    have zsplit : Fin.append (front (m:=3) z) (back (m:=3) z)=z := Fin.append_castAdd_natAdd
    have wsplit : Fin.append (front (m:=5) w) (back (m:=5) w)=w := Fin.append_castAdd_natAdd
    have h := surface H M defined model geometricModel res A ruled ψ nt p3 (front z) (back z) (front w) (back w)
    dsimp only at h
    rw [zsplit,wsplit] at h
    obtain ⟨one,two⟩ := h dim off
    exact ⟨one.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg qn _)),
      fun outside ↦ (two outside).trans (mul_le_mul_of_nonneg_right (le_max_left ..) qn)⟩

/-- The original full-ruling interface also allows a uniform bound on μ=0. -/
theorem fiveTernary_squareCentre_surfaceSupports : ∃ b,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] (κ : k), ∃ S₃ S₄ : Set (Vec (Alg k) 16),
      complexity S₃ b ∧ codimAtLeast S₃ 4 ∧ complexity S₄ b ∧ codimAtLeast S₄ 6 ∧
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ x,H.mapValue x=ternarySquareCentreMap x) → (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      (∀ x,eval x H.residual=κ*(x 2)^3) → ∀ A : ℝ, (κ≠0 → SquareCentreRuledSumBound k κ A) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠3 → ∀ (p : Vec k 3) (v c : Vec k 5) (l : Vec k 3),
        let φ := algebraMap k (Alg k)
        let u := Fin.append (Fin.append p v) (Fin.append c l)
        let T := ‖twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)‖
        affineDim (twoEndpointFiber M (extendVec φ p) (extendVec φ v))=2 → ¬geomGrid S₄ u →
        T≤max 10 A*residueSize k^(3/2:ℝ) ∧ (¬geomGrid S₃ u → T≤max 10 A*residueSize k) := by
  obtain ⟨b,rows⟩ := fiveTernary_squareCentre_surfaceSupports_onOpen
  refine ⟨b,?_⟩
  intro k _ _ _ κ
  obtain ⟨V,W,cv,dv,cw,dw,estimate⟩ := rows k κ
  exact ⟨V,W,cv,dv,cw,dw,fun H M over model geom res A bound ↦
    estimate H M over model geom res A (fun nk ↦ (bound nk).onOpen)⟩

theorem fiveTernary_squareCentre_traceRows (A : ℝ) :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (κ : k)
      (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ x,H.mapValue x=ternarySquareCentreMap x) → (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      (∀ x,eval x H.residual=κ*(x 2)^3) → (κ≠0 → SquareCentreRuledSumBound k κ A) →
      ∀ ψ : AddChar k ℂ, ψ≠1 → ringChar k≠3 → ∀ D : Vec k (8+8) → ℂ,
        (∀ u,‖D u‖≤residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
        rows D fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,cp,rows⟩ := fiveTernary_squareCentre_traceRows_onOpen A
  exact ⟨C,b,cp,fun k _ _ _ κ H M over model geom res bound ↦
    rows k κ H M over model geom res (fun nk ↦ (bound nk).onOpen)⟩

end DimensionGrowth
