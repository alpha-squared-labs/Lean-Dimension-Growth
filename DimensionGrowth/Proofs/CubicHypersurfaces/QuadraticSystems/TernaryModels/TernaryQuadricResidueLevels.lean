/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricFibreDegree
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricContractedLine
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverResidueCount
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Counts on the original finite-field three-space of the scalar levels
of ternary quadratic systems used in the regular-centre compatibility equation. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryQuadrics_regularBase_of_four {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (dim : 4≤finrank k V) (quad : ∀ g∈V,g.IsHomogeneous 2) :
    let S := {p : Point k 3 | ∀ g∈V,p∈hypersurface g}
    S.Finite ∧ S.ncard≤4 := by
  apply ternaryQuadrics_regularBase V (by omega) quad
  intro L lin nz
  by_contra! divides
  have incl : V≤ternaryLinearMultiples L := by
    intro g hg
    obtain ⟨c,eq⟩ := divides g hg
    have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (quad g hg),component_mul_form lin] at top
    refine ⟨homogeneousComponent 1 c,homogeneousComponent_mem 1 c,?_⟩
    change L * homogeneousComponent 1 c=g
    simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,mul_comm L] using top.symm
  let _ : Module.Finite k (ternaryLinearMultiples L) :=
    Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin 3) k 1).map _)
  have cap := Submodule.finrank_mono incl
  rw [ternaryLinearMultiples_finrank L nz] at cap
  omega

private theorem ray_mem {k : Type} [Field k] {x : Vec k 3} (nx : x≠0)
    {g : Poly k 3} (hom : g.IsHomogeneous 2) (van : eval x g=0) :
    Projectivization.mk k x nx∈hypersurface g := by
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
  change eval (Projectivization.mk k x nx).rep g=0
  change (a:k) • x=(Projectivization.mk k x nx).rep at rep
  rw [←rep,hom.eval_smul,van,mul_zero]

/-- A finite projective base of degree at most four gives at most four
ground-field lines of affine zeros, including the origin. -/
theorem ternaryQuadratic_zeroLevel_card {k : Type} [Field k] [Fintype k] (V : Submodule k (Poly k 3))
    (quad : ∀ g∈V,g.IsHomogeneous 2) (base : {p : Point k 3 | ∀ g∈V,p∈hypersurface g}.Finite)
    (size : {p : Point k 3 | ∀ g∈V,p∈hypersurface g}.ncard≤4) :
    {x : Vec k 3 | ∀ g∈V,eval x g=0}.ncard ≤ 1+4*Fintype.card k := by
  classical
  let T := base.toFinset
  let line (p : Point k 3) := Finset.univ.image fun a : k ↦ a • p.rep
  have n (p : Point k 3) : (line p).card≤Fintype.card k := Finset.card_image_le.trans_eq Finset.card_univ
  have sub : {x : Vec k 3 | ∀g∈V,eval x g=0} ⊆ (insert 0 (T.biUnion line) : Finset _) := by
    intro x hx
    by_cases nx : x=0
    · simp [nx]
    apply Finset.mem_insert_of_mem
    let p := Projectivization.mk k x nx
    have on : p∈T := base.mem_toFinset.mpr fun g hg ↦ ray_mem nx (quad g hg) (hx g hg)
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
    change (a:k) • x=p.rep at rep
    exact Finset.mem_biUnion.mpr ⟨p,on,Finset.mem_image.mpr ⟨(a:k)⁻¹,Finset.mem_univ _,by rw [←rep,inv_smul_smul₀ a.ne_zero]⟩⟩
  have cover := (Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
  have sums := (Finset.card_biUnion_le (s:=T) (t:=line)).trans (Finset.sum_le_sum fun i _ ↦ n i)
  have d : T.card≤4 := (Set.ncard_eq_toFinset_card _ base) ▸ size
  simp only [Finset.sum_const,nsmul_eq_mul] at sums
  have bound := sums.trans (Nat.mul_le_mul_right _ d)
  exact cover.trans ((Finset.card_insert_le ..).trans (by omega))

@[expose] def ternaryLevelKernel {k : Type} [Field k] (V : Submodule k (Poly k 3)) (w : Vec k 3) : Submodule k (Poly k 3) :=
  (((aeval w).toLinearMap).comp V.subtype).ker.map V.subtype

theorem ternaryLevelKernel_rank {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (quad : ∀ g∈V,g.IsHomogeneous 2) (w : Vec k 3) (live : ∃ g∈V,eval w g≠0) :
    finrank k (ternaryLevelKernel V w)+1=finrank k V := by
  let _ : Module.Finite k V := Submodule.finiteDimensional_of_le
    (show V≤homogeneousSubmodule (Fin 3) k 2 from quad)
  obtain ⟨g,hg,ng⟩ := live
  let f : Dual k V := ((aeval w).toLinearMap).comp V.subtype
  have fn : f≠0 := fun e ↦ ng (DFunLike.congr_fun e ⟨g,hg⟩)
  change finrank k (f.ker.map V.subtype)+1=finrank k V
  rw [show finrank k (f.ker.map V.subtype)=finrank k f.ker from (Submodule.equivMapOfInjective V.subtype V.injective_subtype f.ker).finrank_eq.symm]
  exact f.finrank_ker_add_one_of_ne_zero fn

theorem ternaryQuadratic_levelCard_of_projectiveBase {k : Type} [Field k] [Fintype k]
    (V : Submodule k (Poly k 3)) (dim : 2≤finrank k V) (quad : ∀ g∈V,g.IsHomogeneous 2)
    (w : Vec k 3) (positive : ∃ g∈V,eval w g≠0) :
    let Z := {x : Vec k 3 | ∀ g∈V,eval x g=eval w g}
    let S := {t : Point k 3 | ∀ g∈ternaryLevelKernel V w,t∈hypersurface g}
    Z.ncard≤8*Fintype.card k ∧ (S.Finite → S.ncard≤4 → Z.ncard≤8) := by
  classical
  intro Z base
  let _ : Module.Finite k V := Submodule.finiteDimensional_of_le
    (show V≤homogeneousSubmodule (Fin 3) k 2 from quad)
  obtain ⟨g,hg,ng⟩ := positive
  let W := ternaryLevelKernel V w
  have dw := ternaryLevelKernel_rank V quad w ⟨g,hg,ng⟩
  change finrank k W+1=finrank k V at dw
  have inside : W≤V := by rintro _ ⟨g,_,rfl⟩;exact g.property
  have van (P : Poly k 3) (hp : P∈W) : eval w P=0 := by obtain ⟨t,ht,rfl⟩ := hp;exact ht
  let S := Finset.univ.filter (·∈Z)
  have member (x : S) := (Finset.mem_filter.mp x.property).2
  have fixed (x : S) : eval x.val g=eval w g := member x g hg
  have nz (x : S) : x.val≠0 := by
    intro eq
    have ev := fixed x
    rw [eq,show eval 0 g=0 from (by simpa using (quad g hg).eval_smul (0:k) 0)] at ev
    exact ng ev.symm
  let cl (x : S) := Projectivization.mk k x.val (nz x)
  let I := Finset.univ.image cl
  have rays (p : Point k 3) (_ : p∈I) : (Finset.univ.filter fun x : S ↦ cl x=p).card≤2 := by
    let P := Finset.univ.filter fun x : S ↦ cl x=p
    rcases P.eq_empty_or_nonempty with emp|⟨x,hx⟩
    · change P.card≤2; simp [emp]
    have two {y : S} (hy : y∈P) : y.val=x.val ∨ y.val=-x.val := by
      have eq := ((Finset.mem_filter.mp hy).2).trans ((Finset.mem_filter.mp hx).2).symm
      obtain ⟨u,eu⟩ := (Projectivization.mk_eq_mk_iff k _ _ (nz y) (nz x)).mp eq
      change (u:k) • x.val=y.val at eu
      have coeff : (u:k)^2=1 := mul_right_cancel₀ ng (by
        rw [one_mul,←fixed x,←(quad g hg).eval_smul,eu,fixed y,fixed x])
      rcases sq_eq_one_iff.mp coeff with e|e <;> simp [←eu,e]
    have cover : P.image Subtype.val⊆{x.val,-x.val} := by
      rintro _ hy
      obtain ⟨y,hmem,rfl⟩ := Finset.mem_image.mp hy
      simpa only [Finset.mem_insert,Finset.mem_singleton] using two hmem
    rw [←Finset.card_image_of_injective P Subtype.val_injective]
    exact (Finset.card_le_card cover).trans Finset.card_le_two
  have count : Z.ncard≤2*I.card := by
    have eq : (S : Set (Vec k 3))=Z := by ext x;simp [S]
    rw [←eq,Set.ncard_coe_finset]
    simpa only [Finset.card_univ,Fintype.card_coe] using Finset.card_le_mul_card_image (f:=cl) Finset.univ 2 rays
  have on {p : Point k 3} (hp : p∈I) {P : Poly k 3} (pW : P∈W) : p∈hypersurface P := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact ray_mem (nz x) (quad P (inside pW)) ((member x P (inside pW)).trans (van P pW))
  obtain ⟨P,hP,nP⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W≠⊥ from fun eq ↦ by rw [eq,finrank_bot] at dw;omega)
  have hq := quad P (inside hP)
  have cone := projectiveCone_vectorCount I {x | eval x P=0}
    (fun p hp u ↦ (hq.eval_smul (u:k) p.rep).trans (by rw [show eval p.rep P=0 from on hp hP,mul_zero]))
  have bd := cone.trans ((finiteFieldPolynomial_zeroCard (n:=2) P nP).trans
    (Nat.mul_le_mul_right _ hq.totalDegree_le))
  have qp : 1<Fintype.card k := Fintype.one_lt_card
  have qle : Fintype.card k≤2*(Fintype.card k-1) := by omega
  have product : I.card*Fintype.card k ≤ (4*Fintype.card k)*Fintype.card k := calc
    _ ≤ I.card*(2*(Fintype.card k-1)) := Nat.mul_le_mul_left _ qle
    _ = 2*(I.card*(Fintype.card k-1)) := by ring
    _ ≤ 2*(2*Fintype.card k^2) := Nat.mul_le_mul_left _ bd
    _ = _ := by ring
  have cap : I.card≤4*Fintype.card k := Nat.le_of_mul_le_mul_right product Fintype.card_pos
  refine ⟨count.trans ((Nat.mul_le_mul_left 2 cap).trans_eq (by ring)),?_⟩
  intro fin small
  have sub : (I : Set (Point k 3))⊆{p | ∀ P∈W,p∈hypersurface P} := fun _ hp _ hP ↦ on hp hP
  have d := ((Set.ncard_coe_finset I).symm.le.trans (Set.ncard_le_ncard sub fin)).trans small
  exact count.trans (Nat.mul_le_mul_left 2 d)

/-- Every nonzero affine level of two or more independent ternary quadrics
has O(q) points. If the homogeneous equations of the level have at least
four independent members, there are at most eight points. -/
theorem ternaryQuadratic_nonzeroLevel_card {k : Type} [Field k] [Fintype k]
    (V : Submodule k (Poly k 3)) (dim : 2≤finrank k V) (quad : ∀ g∈V,g.IsHomogeneous 2)
    (w : Vec k 3) (positive : ∃ g∈V,eval w g≠0) :
    let Z := {x : Vec k 3 | ∀ g∈V,eval x g=eval w g}
    Z.ncard≤8*Fintype.card k ∧ (5≤finrank k V → Z.ncard≤8) := by
  intro Z
  obtain ⟨bound,finite⟩ := ternaryQuadratic_levelCard_of_projectiveBase V dim quad w positive
  refine ⟨bound,fun h ↦ ?_⟩
  have rk := ternaryLevelKernel_rank V quad w positive
  obtain ⟨f,n⟩ := ternaryQuadrics_regularBase_of_four (ternaryLevelKernel V w) (by omega)
    (fun _ ⟨g,_,eq⟩ ↦ eq ▸ quad g g.property)
  exact finite f n

end DimensionGrowth
