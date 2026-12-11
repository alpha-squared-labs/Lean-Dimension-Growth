/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicAxisShift
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The marked conic with a a proper binary quadratic test gives the regular rows in the original coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

set_option maxHeartbeats 1000000 in
theorem nineRankThree_conicSilent_regularOriginalRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (H : Submodule k (Vec k 9)) (L : Vec k 9 ≃ₗ[k] Vec k 9),
      (∀ x,x∈H ↔ back (m:=6) (n:=3) (L x) 0=0) → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (V : QuadricConicFrame M B)
      (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) (linearPullback L.symm.toLinearMap F)=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      V.axis 0=0 → quadricZeroCentreOutputs B V.axis=0 → ∀ J : Vec k 6 →ₗ[k] Vec k 6,
      (∀ b∈M.mulVecLin.range,M*ᵥJ b=b) → (∃ r,¬V.flatSlope c J r) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) A b := by
  obtain ⟨D,j,p₁,Dp,flat⟩ := nineRankThree_conicSilent_regularRows projection
  obtain ⟨A,b,p,ap,axis⟩ := nineRankThree_conicAxisShift_regularRows projection
  obtain ⟨m,pull⟩ := nineRegular_hyperplanePullback ((56+b)+j)
  have pos : 0≤(4:ℝ) := by norm_num
  refine ⟨4+A+D,m,max (max p p₁) 4,add_nonneg (add_nonneg pos ap) Dp,?_⟩
  intro k _ _ _ _ char F hom eff H L hit M sym rank B bh V c ch model marked silent J inv nonflat O ψ nt
  let G := linearPullback L.symm.toLinearMap F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  let sweep (z : Vec k 18) := V.freeSweep (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z))
  let proj (z : Vec k 18) := Fin.tail (V.coordinates (back (m:=6) (front (n:=9) z)))
  let S := {t : Vec k 3 | t 0≠0}
  let W (z : Vec k 18) := quadricRegularCentreScalarPiece G S ψ (front (n:=3) (front (n:=9) z))
    (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))
  have large : 4<ringChar k := (le_max_right ..).trans_lt char
  have size := large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have original : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have geff : effective G=9 := le_antisymm (effective_le_variables G) (eff.symm.le.trans (original ▸ effective_pullback_le_effective L.toLinearMap G))
  have ess := quadricZeroCentre_tangentEssential_of_effective (by omega : 3<Fintype.card k) G cub geff M sym B _ model
  have low : fitsFifth (n:=9) (fun z ↦ if sweep z then 0 else W z) 4 56 :=
    nineRankThree_conicSparse_regularRows G M sym rank B bh V (fun t ↦ eval t c) model S ψ nt (by omega)
  let P (z : Vec k 18) := sweep z ∧ proj z=0
  let Q (z : Vec k 18) := sweep z ∧ proj z≠0
  have ax := axis k ((le_max_left p p₁).trans_lt ((le_max_left ..).trans_lt char)) G cub M sym rank B bh V (fun t ↦ eval t c) model ψ nt P (fun _ h ↦ h.2)
  have high := flat k ((le_max_right p p₁).trans_lt ((le_max_left ..).trans_lt char)) G cub M sym rank B bh ess V c ch model marked silent J inv nonflat ψ nt Q (fun _ h ↦ h)
  apply pull k F H L hit ψ nt _ (add_nonneg (add_nonneg pos ap) Dp)
  apply (fitsFifth_add (add_nonneg pos ap) Dp (fitsFifth_add pos ap low ax) high).of_norm_le
  intro z
  change ‖W z‖≤‖((if sweep z then 0 else W z)+(@ite ℂ (P z) (Classical.propDecidable _) (W z) 0))+(@ite ℂ (Q z) (Classical.propDecidable _) (W z) 0)‖
  by_cases sw : sweep z <;> by_cases eq : proj z=0 <;> simp [P,Q,sw,eq]

end DimensionGrowth
