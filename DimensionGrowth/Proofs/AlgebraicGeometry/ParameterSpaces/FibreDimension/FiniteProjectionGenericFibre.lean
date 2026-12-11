/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.AmbientResidualPencil
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
import Mathlib.Algebra.MvPolynomial.Funext

/-! A general fibre of a prescribed centre-free projection in
characteristic zero has at least the embedded degree many distinct
geometric points. The parameter rows are retained. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}

private def extendProjection (M : Matrix (Fin (d+1)) (Fin n) ℤ) (r : Fin n → ℤ) :
    Matrix (Fin (d+2)) (Fin n) ℤ := fun i j ↦ Fin.cases (r j) (fun t ↦ M t j) i

private theorem extendProjection_tail {E : Type*} [Field E] (M : Matrix (Fin (d+1)) (Fin n) ℤ)
    (r : Fin n → ℤ) (x : Vec E n) : Fin.tail (intMap (extendProjection M r) x)=intMap M x := by
  funext i
  simp [intMap,extendProjection,Fin.tail]

/-- Extending fixed Noether normalization parameters by a single
integer linear form gives a finite birational projection. -/
private theorem separationRow_of_fixedProjection (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I)
    (M : Matrix (Fin (d+1)) (Fin n) ℤ)
    (centre : ∀ x∈zeroLocus k I, intMap M x=0 → x=0) :
    ∃ row : Fin n → ℤ, let B := projectionAlgebra I (projectionForms (extendProjection M row))
      Module.Finite B (Poly k n ⧸ I) ∧ ∃ c : B, c≠0 ∧ ∀ r : Poly k n ⧸ I, c.val*r∈B := by
  let _ : I.IsPrime := proj.2.1
  let R := Poly k n ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let K := FractionRing R
  let E := Alg K
  let ι := (algebraMap K E).comp (algebraMap R K)
  let _ : Algebra k E := (ι.comp (algebraMap k R)).toAlgebra
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  let generic : R →ₐ[k] E := { ι with commutes' := fun _ ↦ rfl }
  have inj : Function.Injective generic := (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  let z (f : R →ₐ[k] E) (i : Fin n) := f (q (X i))
  have value (f : R →ₐ[k] E) : aeval (R:=k) (z f) = f.comp q := by ext; simp [z]
  have on (f : R →ₐ[k] E) : z f ∈ zeroLocus E I := by
    intro g hg
    rw [value,AlgHom.comp_apply,show q g=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero]
  have baseFin := finite_of_projectionCentre (E:=k) I proj.1 _ (projectionForms_hom M)
    (fun x hx zeros ↦ centre x hx (funext fun i ↦ (aeval_projectionForms M x i (K:=k)).symm.trans (zeros i)))
  let T := {x ∈ zeroLocus E I | ∀ i, aeval x (projectionForms (k:=k) M i)=intMap M (z generic) i}
  have finite : T.Finite := projectionAlgebra_finite_fibre I _ baseFin _
  obtain ⟨row,_,separates⟩ := separating_fibre_row T finite (le_refl T.ncard) (z generic)
  let A := extendProjection M row
  let B := projectionAlgebra I (projectionForms A)
  have fin : Module.Finite B R := finite_of_projectionCentre (E:=k) I proj.1 _ (projectionForms_hom A) (by
    intro x hx zeros
    apply centre x hx
    funext i
    exact (aeval_projectionForms A x i.succ (K:=k)).symm.trans (zeros i.succ))
  let _ : Module.Finite B R := fin
  refine ⟨row,fin,projection_conductor_of_unique_lift B generic inj ?_⟩
  intro f agree
  have eq (i) : intMap A (z f) i=intMap A (z generic) i := by
    rw [←aeval_projectionForms (K:=k),←aeval_projectionForms (K:=k),value,value]
    exact agree ⟨_,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have same : z f=z generic := separates _ ⟨on f,fun i ↦ (aeval_projectionForms M (z f) i (K:=k)).trans (eq i.succ)⟩
    (by simpa [A,extendProjection,intMap,linForm] using eq 0)
  have eqMap := (value f).symm.trans ((congrArg (aeval (R:=k)) same).trans (value generic))
  ext t
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact DFunLike.congr_fun eqMap g

/-- The head-axis point lies off the hypersurface presenting the
finite projection. Consequently its general head fibre has exactly as
many distinct residual roots as the original embedded degree. -/
theorem finiteProjection_genericDegreePoints (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I)
    (degree : DimDegree I d δ) (positive : 0<δ) (M : Matrix (Fin (d+1)) (Fin n) ℤ)
    (centre : ∀ x∈zeroLocus k I, intMap M x=0 → x=0) :
    ∃ D : Poly k (d+1), D≠0 ∧ ∀ y, eval y D≠0 →
      ∃ T : Finset (Vec k n), T.card=δ ∧ ∀ z∈T, z∈zeroLocus k I ∧ intMap M z=y := by
  classical
  let _ : I.IsPrime := proj.2.1
  obtain ⟨r,fin,cond⟩ := separationRow_of_fixedProjection I proj M centre
  let A := extendProjection M r
  have geom : primeGeometric I := conePrime_map_algClosed (algebraMap k (Alg k)) I
  obtain ⟨F,kernel,form⟩ := finiteProjection_equation I proj geom degree A fin cond
  have image : intMap A '' zeroLocus k I={y | eval y F=0} := by
    rw [finiteProjection_image I A fin,kernel,zeroLocus_span]
    ext
    simp [aeval_eq_eval]
  let axis : Vec k (d+2) := Pi.single 0 1
  have outside : eval axis F≠0 := by
    intro inImage
    obtain ⟨z,hz,eq⟩ : axis∈intMap A '' zeroLocus k I := image ▸ inImage
    have h := (extendProjection_tail M r z).symm.trans (congrArg Fin.tail eq)
    have zero := centre z hz (h.trans (by ext i; simp [axis,Fin.tail,Fin.succ_ne_zero]))
    have hzero := congrFun eq 0
    simp [zero,intMap,axis] at hzero
  have coeff : F.coeff (Finsupp.single 0 δ) ≠ 0 := (projectionPencil_axisCoefficient form.1).trans_ne outside
  have lo := monomial_le_degreeOf 0 (mem_support_iff.mpr coeff)
  have head : F.degreeOf 0=δ := ((degreeOf_le_totalDegree ..).trans form.1.totalDegree_le).antisymm
    (by simpa only [Finsupp.single_eq_same] using lo)
  obtain ⟨D,nD,fibre⟩ := projectionPencil_distinctRoots form.irreducible (head.symm ▸ positive)
  refine ⟨D,nD,fun y hy ↦ ?_⟩
  obtain ⟨T,card,roots⟩ := fibre y hy
  have lift (a : T) : ∃ z∈zeroLocus k I, intMap A z=Fin.cons a.val y :=
    (show Fin.cons a.val y ∈ intMap A '' zeroLocus k I from image ▸ (roots a.val).mp a.property)
  choose z on eq using lift
  have inj : Function.Injective z := by
    intro a b same
    have equalHeads := congrFun ((eq a).symm.trans ((congrArg (intMap A) same).trans (eq b))) 0
    exact Subtype.ext (by simpa using equalHeads)
  refine ⟨Finset.univ.map ⟨z,inj⟩,by simpa only [Finset.card_map,Finset.card_univ,Fintype.card_coe] using card.trans head,?_⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  exact ⟨on a,(extendProjection_tail M r _).symm.trans ((congrArg Fin.tail (eq a)).trans (Fin.tail_cons ..))⟩

end DimensionGrowth
