/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourOutputSurface
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilBaseLine
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.AmbientResidualPencil
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext

/-! A plane dominating the image of a quaternary quadratic map meets its
base line. Its four restricted conics vanish at that point. In degree five
the image ring therefore fits in 51 monomials, excluding a quartic surface. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

private def planeMonomialPairs : Finset (ℕ × ℕ) :=
  ((Finset.range 6) ×ˢ (Finset.range 11)).filter fun v ↦ v.1+v.2≤10

private theorem planeMonomialPairs_card : planeMonomialPairs.card=51 := by decide

private theorem baseAxis_hilbertBound [CharZero k] (Q : Fin 4 → Poly k 3)
    (quad : ∀ i,(Q i).IsHomogeneous 2) (base : ∀ i,eval (Pi.single 0 1) (Q i)=0) :
    hilbertFunction (RingHom.ker (aeval (R:=k) Q).toRingHom) 5≤51 := by
  classical
  have deg {t : ℕ} {P : Poly k 3} (h : P.IsHomogeneous t) {e : Fin 3 →₀ ℕ} (he : e∈P.support) :
      e 0+e 1+e 2=t := by
    have ht : e.degree=t := by rw [Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.mp he)
    simpa only [Finsupp.degree_eq_sum,Fin.sum_univ_three] using ht
  have axis (i : Fin 4) : (Q i).degreeOf 0≤1 := by
    apply degreeOf_le_iff.mpr
    intro e he
    have total := deg (quad i) he
    by_contra! high
    have same : e=Finsupp.single 0 2 := by
      ext j; fin_cases j <;> simp <;> omega
    exact (mem_support_iff.mp he) (same ▸ (projectionPencil_axisCoefficient (quad i)).trans (base i))
  let enc (v : ℕ × ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![v.1,v.2,10-v.1-v.2]
  let E := planeMonomialPairs.image enc
  have incl : (homogeneousSubmodule (Fin 4) k 5).map (aeval (R:=k) Q).toLinearMap ≤
      restrictSupport k (E : Set (Fin 3 →₀ ℕ)) := by
    rintro _ ⟨p,hp,rfl⟩
    have h₁₀ : (aeval Q p).IsHomogeneous 10 := IsHomogeneous.aeval hp Q quad
    have dz : (aeval Q p).degreeOf 0≤5 := by
      rw [p.as_sum,map_sum]
      apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
      intro a ha
      rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have mul := degreeOf_mul_le 0 (C (p.coeff a)) (∏ i : Fin 4,(Q i)^(a i))
      simp only [degreeOf_C,zero_add] at mul
      have ht : a.degree=5 := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp ha)
      rw [Finsupp.degree_eq_sum] at ht
      exact mul.trans ((degreeOf_prod_le ..).trans ((Finset.sum_le_sum (fun i _ ↦
        (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left (a i) (axis i)).trans_eq (Nat.mul_one _)))).trans_eq ht))
    apply (mem_restrictSupport_iff k).mpr
    intro e he
    have sum := deg h₁₀ he
    have first := (le_degreeOf_of_mem_support 0 he).trans dz
    refine Finset.mem_image.mpr ⟨(e 0,e 1),?_,?_⟩
    · simp [planeMonomialPairs]; omega
    · ext j
      fin_cases j <;> simp [enc]
      omega
  let : Finite (E : Set (Fin 3 →₀ ℕ)) := Finite.of_fintype _
  let : Module.Finite k (restrictSupport k (E : Set (Fin 3 →₀ ℕ))) :=
    Module.Finite.of_basis (basisRestrictSupport k _)
  rw [polynomialOutput_gradedFinrank]
  exact (Submodule.finrank_mono incl).trans ((finrank_restrictSupport_finset k E).le.trans
    ((Finset.card_image_le).trans_eq planeMonomialPairs_card))

private theorem plane_baseAxis {k : Type} [Field k] (U : Submodule k (Vec k 4)) (two : finrank k U=2)
    (E : Vec k 3 →ₗ[k] Vec k 4) (inj : Function.Injective E) :
    ∃ S : Vec k 3 ≃ₗ[k] Vec k 3,E (S (Pi.single 0 1))∈U := by
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U E.range
  have cap := Submodule.finrank_le (U ⊔ E.range)
  rw [finrank_fin_fun] at cap
  rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun,two] at dim
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp
    (show 1≤finrank k (U ⊓ E.range : Submodule k (Vec k 4)) by omega))
  obtain ⟨y,eq⟩ := hv.2
  have ny : y≠0 := fun z ↦ nv (eq ▸ z ▸ E.map_zero)
  let e : Vec k 3 := Pi.single 0 1
  have ne : e≠0 := fun z ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun z 0)
  let P := LinearEquiv.toSpanNonzeroSingleton k _ e ne
  let Q := LinearEquiv.toSpanNonzeroSingleton k _ y ny
  obtain ⟨S,test⟩ := Submodule.exists_linearEquiv_restrict_eq (P.symm.trans Q)
  have rep : (Q 1).val=S (P 1).val := by simpa only [LinearEquiv.trans_apply,P.symm_apply_apply] using test (P 1)
  have sy : y=S e := by simpa [P,Q] using rep
  exact ⟨S,sy ▸ eq ▸ hv.1⟩

/-- A quaternary quadratic image surface whose base contains a line has
degree two or three. The complete relation ideal is principal. -/
theorem quaternaryBaseLine_imageDegree [IsAlgClosed k] [CharZero k] (M : NormalForms k 4 4)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : ∀ z∈U,M.mapValue z=0)
    (upper : ∀ z,(jacobian M.outputs z).rank≤3) :
    ∃ (d : ℕ) (P : Poly k 4), 2≤d ∧ d≤3 ∧ P.IsHomogeneous d ∧ Irreducible P ∧
      RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=k) M.outputs).toRingHom) 2 d := by
  obtain ⟨d,P,lo,cap,hom,irr,ideal,degree⟩ := quaternaryNormal_fourOutputSurface M upper
  refine ⟨d,P,lo,?_,hom,irr,ideal,degree⟩
  obtain ⟨E,inj,_,same⟩ := quaternaryNormal_dominantPlane M (by decide) upper
  obtain ⟨S,on⟩ := plane_baseAxis U two E inj
  let Q (i : Fin 4) := linearPullback E (M.outputs i)
  let A (i : Fin 4) := linearPullback S.toLinearMap (Q i)
  have van (i) : eval (Pi.single 0 1) (A i)=0 := by
    rw [show A i=linearPullback S.toLinearMap (linearPullback E (M.outputs i)) from rfl,
      eval_linearPullback,eval_linearPullback]
    exact congrFun (base _ on) i
  have ker : RingHom.ker (aeval (R:=k) A).toRingHom = RingHom.ker (aeval (R:=k) M.outputs).toRingHom := by
    ext g
    change aeval A g=0 ↔ aeval M.outputs g=0
    rw [←same]
    change aeval A g=0 ↔ aeval Q g=0
    have comp : (aeval (R:=k) A)=(linearPullback S.toLinearMap).comp (aeval Q) := by
      apply MvPolynomial.algHom_ext; intro i; simp [A]
    rw [comp,AlgHom.comp_apply]
    constructor
    · intro zero
      apply MvPolynomial.funext
      intro x
      obtain ⟨x,rfl⟩ := S.surjective x
      have val := congrArg (eval x) zero
      rwa [eval_linearPullback,map_zero] at val
    · intro zero
      rw [zero,map_zero]
  have bound := baseAxis_hilbertBound A (fun i ↦ homogeneous_linearPullback _
    (homogeneous_linearPullback _ (M.quadratic i))) van
  rw [ker,ideal] at bound
  by_contra! bad
  have four : d=4 := by omega
  subst d
  have exactDim := hypersurface_hilbertFunction (N:=3) hom irr.ne_zero 5 (by decide)
  change hilbertFunction (Ideal.span {P}) 5 + 4 = 56 at exactDim
  omega

end DimensionGrowth
