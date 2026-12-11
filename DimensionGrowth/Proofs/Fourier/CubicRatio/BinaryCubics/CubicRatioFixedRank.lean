/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioFixedGraph
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankShear
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialRepresentatives

/-! The same original character and frequency on the fixed source,
transported by an isomorphism of its Artin–Schreier compact tower. -/

@[expose] public noncomputable section
open MvPolynomial CategoryTheory Module
open scoped Classical
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph EllipticArtinSchreier
variable {k : Type} [Field k]
local notation "K" => Alg k

def shearOn {F : Type} [Field F] (w : Vec F 4) (y : Vec F 6) : Vec F 6 :=
  ![y 0,y 1,y 2,y 3,y 4+eval y (offset w),y 5]

def ratioShear {F : Type} [Field F] (w : Vec F 4) : Vec F 6 ≃ₗ[F] Vec F 6 where
  toFun := shearOn w
  invFun := shearOn (-w)
  left_inv y := by ext i;fin_cases i <;> simp [shearOn,offset]; ring
  right_inv y := by ext i;fin_cases i <;> simp [shearOn,offset]; ring
  map_add' x y := by ext i;fin_cases i <;> simp [shearOn,offset]; ring
  map_smul' a x := by ext i;fin_cases i <;> simp [shearOn,offset]; ring

theorem shear_graph (P : Poly k 3) (U : k) (w : Vec K 4) :
    ratioGraph P U 0 = (ratioShear w) ⁻¹' ratioGraph P U w := by
  ext y
  change _ ↔ ratioShear w y∈ratioGraph P U w
  rw [graph_mem,graph_mem]
  let s := ratioShear w
  have frontEq : (s y) ∘ (fun i : Fin 3 ↦ (i.castAdd 1).castAdd 2) =
      y ∘ (fun i : Fin 3 ↦ (i.castAdd 1).castAdd 2) := by funext i;fin_cases i <;> rfl
  have num : eval (s y) (numerator P U)=eval y (numerator P U) := by simp only [numerator,map_mul,eval_C,eval_rename,frontEq]
  have den : eval (s y) denominator=eval y denominator := by simp [denominator,s,ratioShear,shearOn]
  have ofs : eval (s y) (offset w)=eval y (offset w) := by simp [offset,s,ratioShear,shearOn]
  have fix : eval y (offset (0:Vec K 4))=0 := by simp [offset]
  change _ ↔ eval (s y) denominator≠0 ∧ y 4+eval y (offset w)=_ ∧ y 5=1
  rw [num,den,ofs,fix,add_zero,add_left_inj]

theorem rank_eq_fixed [Fintype k] (odd : ringChar k≠2) (P : Poly k 3) (deg : P.totalDegree≤3)
    (nz : P≠0) (U : k) (hu : U≠0) (ψ : AddChar k ℂ) (w : Vec K 4) (i : ℕ) :
    referenceEtale.rank (ratioPhase P U) ψ w i =
      referenceEtale.rank (fixedTwists P U).family ψ (Fin.append (0:Vec K 0) w) i := by
  let S := ratioGraph P U w
  let T := ratioGraph P U 0
  let cS : ∃ c, complexity S c := ⟨_,graph_complexity P deg U w⟩
  let cT : ∃ c, complexity T c := ⟨_,graph_complexity P deg U 0⟩
  let L := ratioShear w
  let frame := frameClosure S T L (shear_graph P U w)
  have preserve (f q : Poly K 6) (compat : ∀ y, eval (L y) f=eval y q) :
      frame (Ideal.Quotient.mk _ f)=Ideal.Quotient.mk _ q := by
    change Ideal.Quotient.mk _ (linearPullback L.toLinearMap f)=_
    exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.funext fun y ↦ (eval_linearPullback ..).trans (compat y))
  let e := compact_equiv_on_principal S T (X 4) (X 4+offset w) denominator denominator
    cS cT (graph_nonempty P U w) (graph_nonempty P U 0) (graph_principal P U w) (graph_principal P U 0)
    frame (preserve _ _ (by intro y;simp [denominator,L,ratioShear,shearOn]))
    (preserve _ _ (by intro y;simp [L,ratioShear,shearOn])) odd geometricCoefficientEmbedding ψ i
  rw [rank_eq_coordinateGraph odd P deg nz U hu]
  let seed := referenceEtaleGraphSeed.withBettiGraphRanks geometricCoefficientEmbedding
  let A := Deligne.phaseCoordinateGraph (ratioPhase P U)
  let B := (fixedTwists P U).family
  have a := ranks_of_representatives seed geometricCoefficientEmbedding A w (X 4) 1
    (by intro y _;exact eval_X ..) (by intro y hy; rw [map_one];exact ((graph_mem P U w y).mp hy).2.2.symm)
    cS (fun y _ ↦ by simp) odd ψ i
  have b := ranks_of_representatives seed geometricCoefficientEmbedding B (Fin.append (0:Vec K 0) w) (X 4+offset w) 1
    (by intro y _;exact (fixedValue P U w y).symm) (by intro y _;simp [B,fixedTwists,Twists.family,geometric])
    cT (fun y _ ↦ by simp) odd ψ i
  refine a.trans (Eq.trans ?_ b.symm)
  have one (D : Set (Vec K 6)) : ∀ x ∈ D, eval x (1 : Poly K 6) = 1 := fun x _ ↦ map_one (eval x)
  unfold geometricWeightedPolynomialCompactModule
  rw [dite_eq_left (one (A.domain w)),dite_eq_left (one (B.domain (Fin.append (0:Vec K 0) w)))]
  exact e.some.toLinearEquiv.finrank_eq

end DimensionGrowth.CubicRatio
