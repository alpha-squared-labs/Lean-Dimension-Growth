/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticFibreSupport
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightPointEndomorphismPowers

/-! Construction of the full End spectrum demanded by the nine-variable fourth-moment argument on a
single original geometric point. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1)

include odd desc size nt in
/-- A positive rank at one original geometric point supplies actual End
trace data over every extension of its field of definition. -/
theorem arithmeticSeed_pointEndomorphismData (z : Vec (Alg k) p) (i : ℕ)
    (hit : (H).weightRank A ψ z i i ≠ 0) :
    Nonempty (TopWeightEndomorphismData (H) A ψ i 0 {z}) := by
  classical
  let Q := residueSize (parameterResidueField z)
  let R (w : Vec (Alg k) p) := (σ).eigenvalues A ψ (parameterResidueField w).val (residueParameter w) i
  have hq : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have tr := traceAndWeights_of_nonprincipalSpectra raw ι (nonprincipalSpectra_of_polynomialFibres raw ι
    (polynomialFibreSpectra raw ι))
  have wt := ((tr k p n A ψ odd desc ⟨b,size⟩ nt (parameterResidueField z) (parameterResidueField z).val
    (residueParameter z)).1 i).2.2.1 (i:ℤ)
  have pos : 0 < ((R z).filter (fun α ↦ ‖α‖ = Q^((i:ℝ)/2))).card := by
    apply Nat.pos_of_ne_zero
    intro zero
    apply hit
    refine wt.trans ?_
    change ((R z).filter (fun α ↦ ‖α‖ = Q^(((i:ℤ):ℝ)/2))).card = 0
    simpa only [Int.cast_natCast] using zero
  obtain ⟨u,roots,formula⟩ := topWeightEndTrace_residuePowers (R z) hq i pos
  choose F y same deg card using fun m : ℕ ↦ topWeightExtension_of_residueDegree z (max 1 m) (by omega)
  have card₁ : residueSize (F 1).carrier = Q := by simpa using card 1
  refine ⟨⟨F,fun m hm ↦ by rw [card₁]; exact (card m).trans (by rw [max_eq_right (by omega : 1 ≤ m)]),
    u,roots,0,Fin.elim0,Fin.elim0,fun t ↦ t.elim0,?_⟩⟩
  intro m hm
  have hm' : 1 ≤ m := by omega
  have field : residueSize (F m).carrier = Q^m := by simpa only [max_eq_right hm'] using card m
  have points : (F m).points {z} = {y m} := by
    ext v
    simp only [TopWeightExtension.mem_points,Set.mem_singleton_iff,Finset.mem_singleton]
    rw [←same m]
    constructor
    · exact fun h ↦ funext fun j ↦ (F m).embedding.injective (congrFun h j)
    · exact congrArg _
  have powRoots := arithmeticSeed_eigenvalues_residuePower raw ι A ψ odd desc size nt (F m).embedding (y m) i
  change (σ).eigenvalues A ψ (F m).embedding (y m) i = (R (extendVec (F m).embedding.toRingHom (y m))).map (·^_) at powRoots
  rw [same m,deg m,max_eq_right hm'] at powRoots
  simp only [points,Finset.sum_singleton,pow_zero,Fintype.sum_empty,add_zero,one_mul]
  change topWeightEndTrace (residueSize (F m).carrier) i ((σ).eigenvalues A ψ (F m).embedding (y m) i) = _
  rw [powRoots,field]
  exact formula m hm

end DimensionGrowth
