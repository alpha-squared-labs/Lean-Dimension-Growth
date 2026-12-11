/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! Geometric points of the projected hypersurface, including the
exceptional fibres. The common conductor exhibits an actual nonempty
open with singleton geometric fibres. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Lying over extends a geometric point of a finite subalgebra.
Its residue field may be a nontrivial extension of the ground field. -/
theorem lift_projection_point {k R E : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Field E] [IsAlgClosed E] [Algebra k E] (B : Subalgebra k R) [Module.Finite B R] (v : B →ₐ[k] E) :
    ∃ f : R →ₐ[k] E, ∀ b : B, f b.val = v b := by
  let : Algebra.IsIntegral B R := Algebra.IsIntegral.of_finite _ _
  let p := RingHom.ker v.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime v.toRingHom
  obtain ⟨Q,hQ,over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R) p (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap B R) from Subtype.val_injective)]
    exact bot_le)
  let : Q.IsPrime := hQ
  let C := B ⧸ Q.under B
  let D := R ⧸ Q
  let res : C →+* E := Ideal.Quotient.lift (Q.under B) v.toRingHom (fun b hb ↦ (show b ∈ p from over ▸ hb))
  have inj : Function.Injective res := (injective_iff_map_eq_zero res).mpr fun u hu ↦ by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (over.symm ▸ (show b ∈ p from hu))
  let : Algebra C E := res.toAlgebra
  let : FaithfulSMul C E := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  let : Module.IsTorsionFree C D := (Module.isTorsionFree_iff_algebraMap_injective).mpr Ideal.algebraMap_quotient_injective
  let : Module.IsTorsionFree C E := (Module.isTorsionFree_iff_algebraMap_injective).mpr inj
  let : Algebra.IsAlgebraic C D := Algebra.IsIntegral.isAlgebraic
  let g : D →ₐ[C] E := IsAlgClosed.lift
  let f := g.toRingHom.comp (Ideal.Quotient.mk Q)
  have agree (b : B) : f b.val = v b := g.commutes (Ideal.Quotient.mk (Q.under B) b)
  exact ⟨{ f with commutes' := fun a ↦ (agree (algebraMap k B a)).trans (v.commutes a) },agree⟩

private def conePointEval {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ} {I : Ideal (Poly k n)}
    (x : Vec E n) (hx : x ∈ zeroLocus E I) : (Poly k n ⧸ I) →ₐ[k] E :=
  Ideal.Quotient.liftₐ I (aeval x) hx

private theorem eval_projected {k E : Type*} [Field k] [Field E] [Algebra k E] {n m : ℕ}
    {I : Ideal (Poly k n)} (A : Matrix (Fin m) (Fin n) ℤ) (x : Vec E n) (hx : x ∈ zeroLocus E I) :
    (conePointEval x hx).comp (projectionMap I A) = aeval (R := k) (intMap A x) := by
  ext i
  simp only [AlgHom.comp_apply,projectionMap,aeval_X]
  exact aeval_projectionForms A x i (K := k)

/-- The image is the whole geometric zero locus of the projected kernel,
at all closed points and over every algebraically closed overfield. -/
theorem finiteProjection_image {k E : Type*} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]
    {n m : ℕ} (I : Ideal (Poly k n)) [I.IsPrime] (A : Matrix (Fin m) (Fin n) ℤ)
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly k n ⧸ I)) :
    intMap A '' zeroLocus E I = zeroLocus E (RingHom.ker (projectionMap I A)) := by
  let R := Poly k n ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let ψ := projectionMap I A
  let P := RingHom.ker ψ.toRingHom
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ p hp
    rw [← eval_projected A x hx,AlgHom.comp_apply,show ψ p = 0 from hp,map_zero]
  · intro hy
    let e := Ideal.quotientKerEquivRange ψ
    let ybar := Ideal.Quotient.liftₐ P (aeval (R := k) y) hy
    let v : ψ.range →ₐ[k] E := ybar.comp e.symm.toAlgHom
    have val (p : Poly k m) : v (ψ.rangeRestrict p) = aeval y p := by
      have rep : e.symm (ψ.rangeRestrict p) = Ideal.Quotient.mk P p := e.injective (by rw [AlgEquiv.apply_symm_apply]; rfl)
      change ybar (e.symm _) = _
      rw [rep]; rfl
    let : Module.Finite ψ.range R := (projectionMap_range I A).symm ▸ fin
    obtain ⟨f,agrees⟩ := lift_projection_point ψ.range v
    let x (i : Fin n) := f (q (X i))
    have eq : aeval (R := k) x = f.comp q := by ext i; simp [x]
    have hx : x ∈ zeroLocus E I := fun p hp ↦ (DFunLike.congr_fun eq p).trans (by
      change f (q p) = 0; rw [show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero])
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    have h := (agrees (ψ.rangeRestrict (X i))).trans ((val (X i)).trans (aeval_X _ _))
    rw [← aeval_projectionForms A x i (K := k),eq,AlgHom.comp_apply]
    change f (q (aeval (R := k) (projectionForms A) (X i))) = y i at h
    rwa [aeval_X] at h

/-- Finiteness and a conductor give the geometric clauses of `Claim.finiteProjection`, with a
polynomial witnessing the singleton-fibre open. -/
theorem projectionGeometry_of_conductor {k : Type*} [Field k] [CharZero k] {n m : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (A : Matrix (Fin m) (Fin n) ℤ)
    (G : Poly k m) (kernel : RingHom.ker (projectionMap I A) = Ideal.span {G})
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly k n ⧸ I))
    (cond : ∃ b : projectionAlgebra I (projectionForms A), b ≠ 0 ∧ ∀ r : Poly k n ⧸ I,
      b.val * r ∈ projectionAlgebra I (projectionForms A)) : projectionGeometry I A G := by
  classical
  let : I.IsPrime := hi.2.1
  let E := Alg k
  let ψ := projectionMap I A
  let q := Ideal.Quotient.mkₐ k I
  have finite (y : Vec E m) : (zeroLocus E I ∩ (intMap A ⁻¹' {y})).Finite := by
    have eq : {x ∈ zeroLocus E I | ∀ i, aeval x (projectionForms (k := k) A i) = y i} =
        zeroLocus E I ∩ (intMap A ⁻¹' {y}) := by
      ext x; simp only [aeval_projectionForms,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
        Set.mem_singleton_iff,funext_iff]
    exact eq ▸ projectionAlgebra_finite_fibre I (projectionForms A) fin y
  refine ⟨?_,?_,finite,?_⟩
  · intro x hx vanish
    by_contra nz
    obtain ⟨i,nei⟩ := Function.ne_iff.mp nz
    have inj : Function.Injective (fun a : E ↦ a • x) := fun _ _ h ↦ mul_right_cancel₀ nei (congrFun h i)
    have bad := (finite 0).subset (show Set.range (fun a : E ↦ a • x) ⊆ _ by
      rintro _ ⟨a,rfl⟩
      have hom := homogeneousIdeal_map_coefficients (algebraMap k E) I hi.1
      rw [← zeroLocus_extend_coefficients I] at hx ⊢
      exact ⟨homogeneous_zeroLocus_smul _ (fun _ hf t ↦ homogeneousComponent_mem_of_mem hom hf t) hx a,
        show intMap A (a • x) = 0 from by rw [intMap_scale,vanish,smul_zero]⟩)
    exact (Set.infinite_range_of_injective inj) bad
  · rw [finiteProjection_image I A fin,kernel,zeroLocus_span]
    ext y
    change (∀ p ∈ ({G} : Set _), aeval y p = 0) ↔ eval y (geometric G) = 0
    simp only [Set.mem_singleton_iff,forall_eq,geometric,eval_map,aeval_def]
  · rw [← projectionMap_range] at cond
    obtain ⟨b,nb,den⟩ := cond
    obtain ⟨H,rep⟩ := b.property
    have val (x : Vec E n) (hx : x ∈ zeroLocus E I) (p : Poly k m) :
        conePointEval x hx (ψ p) = eval (intMap A x) (geometric p) := by
      rw [geometric,eval_map]
      exact DFunLike.congr_fun (eval_projected A x hx) p
    refine ⟨geometric H,?_,?_⟩
    · by_contra! none
      apply nb
      apply Subtype.ext
      change b.val = 0
      rw [← rep]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := E) I]
      exact fun x hx ↦ (val x hx H).trans (none x hx)
    · intro x hx z hz openH same
      have agree (r : ψ.range) : conePointEval x hx r.val = conePointEval z hz r.val := by
        obtain ⟨p,hp⟩ := r.property
        change ψ p = r.val at hp
        rw [← hp,val x hx,val z hz,same]
      have n : conePointEval x hx b.val ≠ 0 := fun he ↦ openH ((val x hx H).symm.trans ((congrArg (conePointEval x hx) rep).trans he))
      funext i
      have eq := agree ⟨b.val*q (X i),den (q (X i))⟩
      change conePointEval x hx (b.val*q (X i)) = conePointEval z hz (b.val*q (X i)) at eq
      rw [map_mul,map_mul,← agree b] at eq
      exact (aeval_X x i).symm.trans ((mul_left_cancel₀ n eq).trans (aeval_X z i))

/-- Finite birational projection over every fixed number field. The integer matrix bound δ is
uniform over fields, equations and embeddings of the given degree.

T. D. Browning, D. R. Heath-Brown and P. Salberger, *Counting rational points on algebraic
varieties* (2006), Theorem 1, Lemmas 3 and 6 and §3, for the projection argument over ℚ. -/
theorem finiteProjection : Claim.finiteProjection := by
  apply finiteProjection_of_geometry
  intro N δ hδ
  refine ⟨δ,?_⟩
  intro k _ _ I d hi hg degree
  obtain ⟨A,small,fin,cond⟩ := boundedBirationalProjection I hi hg degree (by omega)
  obtain ⟨G,kernel,hG⟩ := finiteProjection_equation I hi hg degree A fin cond
  exact ⟨A,G,small,hG,projectionGeometry_of_conductor I hi A G kernel fin cond⟩

end DimensionGrowth
