/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayCut
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! Ground normal directions on the common-factor plane. Its marked
slice and the residual line cover every critical normal displacement. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k]

private theorem functional_eq (a : Vec k 3) : functionalPolynomial (dotProductEquiv k (Fin 3) a)=linForm a := by
  obtain ⟨u,hu⟩ := homogeneous_one (functionalPolynomial_hom (dotProductEquiv k (Fin 3) a))
  have eq : u=a := by
    funext i
    have val := eval_functionalPolynomial (dotProductEquiv k (Fin 3) a) (Pi.single i 1)
    rw [hu,show eval (Pi.single i 1) (linForm u)=u ⬝ᵥ Pi.single i 1 by simp [linForm,dotProduct],dotProduct_single_one] at val
    exact val.trans (dotProduct_single_one a i)
  exact hu.trans (congrArg linForm eq)

theorem normalPlaneFrame (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B) (nb : ¬regularBase M B)
    (ndiv : ¬∀ P∈(quadricRadicalOutputMap M B).range,X 0∣P) :
    ∃ (J : Dual k (Vec k 3)) (q : Vec k 3) (m : Vec k 6) (W R : Submodule k (Vec k 3)),
      J≠0 ∧ (∀ P∈(quadricRadicalOutputMap M B).range,functionalPolynomial J∣P) ∧ J q=0 ∧ q 0=1 ∧
      M*ᵥm=quadricZeroCentreOutputs B q ∧ finrank k W≤1 ∧ finrank k R≤1 ∧
      ∀ p : Vec k 3,p 0=0 → quadricRadicalZeroLevel M B p → p∈W ∨ p∈R := by
  unfold regularBase at nb
  push_neg at nb
  obtain ⟨L,lin,nz,div⟩ := nb
  obtain ⟨a,ha⟩ := homogeneous_one lin
  let J := dotProductEquiv k (Fin 3) a
  have eq : functionalPolynomial J=L := (functional_eq a).trans ha.symm
  have nj : J≠0 := fun zero ↦ nz (by rw [ha,show a=0 from (dotProductEquiv k (Fin 3)).map_eq_zero_iff.mp zero];simp [linForm])
  have tail : ∃ i : Fin 3,i≠0 ∧ a i≠0 := by
    by_contra! no
    apply ndiv;intro P hp;apply dvd_trans _ (div P hp)
    rw [ha,linForm,Finset.sum_eq_single (0:Fin 3) (fun j _ nj ↦ by rw [no j nj,map_zero,zero_mul]) (by simp)]
    exact dvd_mul_left _ _
  obtain ⟨i,ni,ai⟩ := tail
  let e (j : Fin 3) : Vec k 3 := Pi.single j 1
  let q := e 0-(a 0/a i) • e i
  have read (j : Fin 3) : J (e j)=a j := by change a ⬝ᵥ Pi.single j (1:k)=a j;exact dotProduct_single_one a j
  have jq : J q=0 := by rw [show q=_ from rfl,map_sub,map_smul,read,read,smul_eq_mul,div_mul_cancel₀ _ ai,sub_self]
  have first : q 0=1 := by simp [q,e,Pi.single_apply,ni,Ne.symm ni]
  have root : eval q L=0 := by rw [←eq,eval_functionalPolynomial,jq]
  let V := (quadricRadicalOutputMap M B).range
  have dim := quadricRadicalOutput_finrank M B ess
  obtain ⟨R,rR,cover⟩ := residualLine V (by change finrank k (quadricRadicalOutputMap M B).range=2;omega)
    (quadricRadicalOutput_homogeneous M B bh) L lin nz div
  obtain ⟨m,hm⟩ := (zeroLevel_iff_lift M sym B q).mp (fun r ↦ (cover q).mpr (Or.inl root) _ ⟨r,rfl⟩)
  let f := LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) (0:Fin 3)
  let W := J.ker ⊓ f.ker
  have le : W≤J.ker := inf_le_left
  have prop : W≠J.ker := fun equal ↦ (first ▸ one_ne_zero) ((show q∈W from equal ▸ jq).2 : q 0=0)
  have small : finrank k W < finrank k J.ker := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le prop)
  have kr := Module.Dual.finrank_ker_add_one_of_ne_zero nj
  rw [Module.finrank_fin_fun] at kr
  have sw : finrank k W≤1 := by omega
  refine ⟨J,q,m,W,R,nj,eq ▸ div,jq,first,hm,sw,rR.le,?_⟩
  intro p mask fr
  rcases (cover p).mp (fun Q hQ ↦ by obtain ⟨r,rfl⟩ := hQ;exact fr r) with hit|inR
  · exact Or.inl ⟨(eval_functionalPolynomial J p).symm.trans (eq.symm ▸ hit),mask⟩
  · exact Or.inr inR

end DimensionGrowth.NineRankFour
