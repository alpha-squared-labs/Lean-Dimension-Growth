/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedSweep
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeDiscriminantTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedRowSum

/-! The three singular pencil members account for all contracted lines
of a net with a nonsingular member, including every free-scalar locus. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_smoothMember_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      (∃ Q∈(quadricRadicalOutputMap M B).range,(quadricHessian k 3 Q).det≠0) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,na,freeRows⟩ := nineRankThree_freeTest_rows projection
  refine ⟨32+A+A+A,56+b+b+b,max p 2,by positivity,?_⟩
  intro k _ _ _ char F hom M sym rank B bh ess smooth C model ψ nt
  let f := quadricRadicalOutputMap M B
  obtain ⟨P,vp,np⟩ := smooth
  have dim := quadricRadicalOutput_finrank M B ess
  change finrank k f.range+M.rank=6 at dim
  have qhom := quadricRadicalOutput_homogeneous M B bh
  obtain ⟨T,valid,test⟩ := ternaryDiscriminant_threeTests f.range (by omega) qhom vp np
  choose c hc using (fun i ↦ (valid i).1)
  have nc (i) : c i≠0 := by rintro nil;exact (valid i).2 ((hc i).symm.trans (nil ▸ f.map_zero))
  have regular (L : Poly k 3) (lin : L.IsHomogeneous 1) (_ : L≠0) : ∃ Q∈f.range,¬L∣Q :=
    ⟨P,vp,fun div ↦ np (ternaryQuadric_linearFactor_det_zero (qhom _ vp) lin div)⟩
  let v (z : Vec k 18) := front (n:=3) (back (m:=9) (n:=9) z)
  let u (z : Vec k 18) := back (m:=6) (n:=3) (front (n:=9) z)
  let good (i : Fin 3) (z : Vec k 18) := (c i).val ⬝ᵥ v z=0 ∧ eval (u z) (f (c i))=0
  let G (z : Vec k 18) := quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
    (front (n:=3) (front (n:=9) z)) (v z) (u z) (back (m:=6) (back (m:=9) z))
  let H (z : Vec k 18) := if ∀ i,¬good i z then G z else 0
  have base : fitsFifth (n:=9) H 32 56 := by
    apply fitsFifth_of_finiteSupports (b:=19) (fun _ : Unit ↦ ((9/2:ℝ),0)) (fun _ ↦ Set.univ)
    · intro i;norm_num
    · intro i;decide
    · intro i;exact NineRegular.wholeSize
    · intro i;exact Or.inr ⟨by decide,by simp [affineDim_univ]⟩
    intro z
    refine ⟨(),Set.mem_univ _,?_⟩
    by_cases yes : ∀ i,¬good i z
    · rw [show H z=G z from ite_eq_left yes]
      exact nineRankThree_threeTest_bound F M sym rank B bh ess regular c (by simpa only [←hc] using test) C model _ ψ nt
        (by omega) _ _ _ _ yes
    · rw [show H z=0 from ite_eq_right yes,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let X (i : Fin 3) (z : Vec k 18) := if good i z ∧ ∀ j < i,¬good j z then G z else 0
  have each (i : Fin 3) : fitsFifth (n:=9) (X i) A b := by
    apply (freeRows k ((le_max_left ..).trans_lt char) F hom M sym rank B bh ess regular C model (c i) (nc i) ψ nt
      (fun z ↦ good i z ∧ ∀ j < i,¬good j z) (fun _ h ↦ h.1)).of_norm_le
    intro z
    by_cases yes : good i z ∧ ∀ j < i,¬good j z <;> simp only [X,yes,ite_false,G,v,u,le_refl]
  have combined := fitsFifth_add (by positivity : 0≤32+A+A) na (fitsFifth_add (by positivity : 0≤32+A) na
    (fitsFifth_add (by norm_num : (0:ℝ)≤32) na base (each 0)) (each 1)) (each 2)
  apply combined.of_norm_le
  intro z
  change ‖G z‖≤‖H z+X 0 z+X 1 z+X 2 z‖
  have h2 : (∀ j : Fin 3,j<2 → ¬good j z) ↔ ¬good 0 z ∧ ¬good 1 z := by simp [Fin.forall_fin_succ]
  have all : (∀ j : Fin 3,¬good j z) ↔ ¬good 0 z ∧ ¬good 1 z ∧ ¬good 2 z := by simp [Fin.forall_fin_succ]
  by_cases a : good 0 z <;> by_cases d : good 1 z <;> by_cases e : good 2 z <;> simp [H,X,all,h2,a,d,e]

end DimensionGrowth
