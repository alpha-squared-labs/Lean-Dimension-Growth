/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourResidualLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourConeDirections
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! The homogeneous quadratic recording the linear ray phase cuts the
common-factor plane in at most two times the field size many vectors. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k]

def rayCut (B : Fin 6 → Poly k 3) (y : Vec k 6) (l : Vec k 3) : Poly k 3 :=
  C 2*X 0*linForm l-∑ i,C (y i)*B i

theorem rayCut_eval (B : Fin 6 → Poly k 3) (y : Vec k 6) (l t : Vec k 3) :
    eval t (rayCut B y l)=2*t 0*dot l t-dot y (quadricZeroCentreOutputs B t) := by
  simp only [rayCut,map_sub,map_mul,eval_C,eval_X,map_sum,linForm];rfl

theorem rayCut_homogeneous (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (y : Vec k 6) (l : Vec k 3) :
    (rayCut B y l).IsHomogeneous 2 := by
  have lin : (linForm l).IsHomogeneous 1 := (homogeneousSubmodule (Fin 3) k 1).sum_mem
    fun j _ ↦ (isHomogeneous_X k j).C_mul _
  exact ((((isHomogeneous_X k (0:Fin 3)).C_mul 2).mul lin).sub
    (IsHomogeneous.sum _ _ _ (fun j _ ↦ (bh j).C_mul (y j))))

theorem planeCut_card [Fintype k] (V : Submodule k (Vec k 3)) (two : finrank k V=2)
    (H : Poly k 3) (degree : H.totalDegree≤2) {q : Vec k 3} (inq : q∈V) (live : eval q H≠0) :
    {t : Vec k 3 | t∈V ∧ eval t H=0}.ncard≤2*Fintype.card k := by
  let E : Vec k 2 ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun,two])
  let L := V.subtype.comp E.toLinearMap
  let P := linearPullback L H
  have rep : L (E.symm ⟨q,inq⟩)=q := congrArg Subtype.val (E.apply_symm_apply ⟨q,inq⟩)
  have nz : P≠0 := by
    intro z;apply live;rw [←rep,←eval_linearPullback,show linearPullback L H=0 from z,map_zero]
  let Z := {x : Vec k 2 | eval x P=0}
  have sub : {t : Vec k 3 | t∈V ∧ eval t H=0}⊆L '' Z := by
    intro t ⟨inV,hit⟩
    have eq : L (E.symm ⟨t,inV⟩)=t := congrArg Subtype.val (E.apply_symm_apply ⟨t,inV⟩)
    exact ⟨E.symm ⟨t,inV⟩,(eval_linearPullback L _ H).trans ((congrArg (fun x ↦ eval x H) eq).trans hit),eq⟩
  have bound := finiteFieldPolynomial_zeroCard (n:=1) P nz
  rw [pow_one] at bound
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (s:=Z) (f:=L) (Set.toFinite _)).trans (bound.trans
    (Nat.mul_le_mul_right _ ((linearPullback_totalDegree_le L H).trans degree))))

theorem badRayVectors_card [Fintype k] (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (J : Module.Dual k (Vec k 3)) (ne : J≠0) (div : ∀ P∈(quadricRadicalOutputMap M B).range,functionalPolynomial J∣P)
    (H : Poly k 3) (deg : H.totalDegree≤2) {q : Vec k 3} (on : J q=0) (active : eval q H≠0) :
    {t : Vec k 3 | quadricZeroCentreOutputs B t∈M.mulVecLin.range ∧ eval t H=0}.ncard ≤ 3*Fintype.card k := by
  let V := (quadricRadicalOutputMap M B).range
  have dim := quadricRadicalOutput_finrank M B ess
  have nz : functionalPolynomial J≠0 := by
    intro z;apply ne;apply LinearMap.ext;intro x
    change J x=0;rw [←eval_functionalPolynomial J x,z,map_zero]
  obtain ⟨W,rW,cover⟩ := residualLine V (by change finrank k (quadricRadicalOutputMap M B).range=2;omega)
    (quadricRadicalOutput_homogeneous M B bh) _ (functionalPolynomial_hom _) nz div
  let cut := {t : Vec k 3 | t∈J.ker ∧ eval t H=0}
  have ker := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  rw [Module.finrank_fin_fun] at ker
  have bound : cut.ncard≤2*Fintype.card k := planeCut_card J.ker (by omega) H deg on active
  have incl : {t : Vec k 3 | quadricZeroCentreOutputs B t∈M.mulVecLin.range ∧ eval t H=0}⊆cut∪(W:Set _) := by
    intro t ⟨ht,z⟩
    have base := (zeroLevel_iff_lift M sym B t).mpr ht
    rcases (cover t).mp (fun P hP ↦ by obtain ⟨r,rfl⟩ := hP;exact base r) with a|b
    · exact Or.inl ⟨(eval_functionalPolynomial J t).symm.trans a,z⟩
    · exact Or.inr b
  have card : (W:Set (Vec k 3)).ncard=Fintype.card k := by
    change Nat.card W=Fintype.card k
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k) (V:=W),rW,pow_one]
  exact (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _ |>.trans (by omega))

end DimensionGrowth.NineRankFour
