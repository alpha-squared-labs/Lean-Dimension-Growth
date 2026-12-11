/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.AmbientResidualPencil
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Choose the inner centre after a finite, degree-preserving projection
of the original component onto a hypersurface. Its image and the
original centre can both be required to be smooth. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}

/-- Finite linear presentation of the original cone by a hypersurface
of its actual embedded degree, on points over the chosen algebraically
closed field. Every target point lifts, including special points. -/
theorem projectionPencil_hypersurfaceImage (I : Ideal (Poly k n))
    (proj : IsProjectiveIdeal I) (degree : DimDegree I d δ) (high : 2 ≤ δ) :
    ∃ (A : Vec k n →ₗ[k] Vec k (d+2)) (G : Poly k (d+2)),
      G.IsHomogeneous δ ∧ Irreducible G ∧ Function.Surjective A ∧
      A '' zeroLocus k I = {z | eval z G = 0} ∧
      ∀ y, {x ∈ zeroLocus k I | A x = y}.Finite := by
  let _ : I.IsPrime := proj.2.1
  have geom : primeGeometric I := conePrime_map_algClosed (algebraMap k (Alg k)) I
  obtain ⟨M,_,fin,cond⟩ := boundedBirationalProjection I proj geom degree (by omega)
  obtain ⟨G,kernel,hG⟩ := finiteProjection_equation I proj geom degree M fin cond
  let A := (M.map (Int.castRingHom k)).mulVecLin
  have val (x : Vec k n) : A x = intMap M x := rfl
  have cover : A '' zeroLocus k I = {z | eval z G = 0} := by
    change intMap M '' zeroLocus k I = _
    rw [finiteProjection_image I M fin,kernel,zeroLocus_span]
    ext z
    simp [aeval_eq_eval]
  have span := irreducibleHypersurface_span hG.1 hG.irreducible high
  have onto : Function.Surjective A := LinearMap.range_eq_top.mp (top_unique (by
    rw [←span,←cover]
    exact Submodule.span_le.mpr (by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self A x)))
  refine ⟨A,G,hG.1,hG.irreducible,onto,cover,fun y ↦ ?_⟩
  apply (projectionAlgebra_finite_fibre I (projectionForms M) fin y).subset
  exact fun x hx ↦ ⟨hx.1,fun i ↦ (aeval_projectionForms M x i (K:=k)).trans (congrFun hx.2 i)⟩

omit [IsAlgClosed k] [CharZero k] in
private theorem coordinatePointFrame {m : ℕ} (z : Vec k (m+1)) (nz : z ≠ 0) :
    ∃ e : Vec k (m+1) ≃ₗ[k] Vec k (m+1), e (Pi.single 0 1) = z := by
  let u : Vec k (m+1) := Pi.single 0 1
  have nu : u ≠ 0 := fun h ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa [u] using congrFun h 0)
  let l := (LinearEquiv.toSpanNonzeroSingleton k _ u nu).symm.trans (LinearEquiv.toSpanNonzeroSingleton k _ z nz)
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq l
  refine ⟨e,?_⟩
  have h := he (LinearEquiv.toSpanNonzeroSingleton k _ u nu 1)
  simp only [l,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  simpa only [LinearEquiv.toSpanNonzeroSingleton_one] using h.symm

omit [CharZero k] in
private theorem projectionPencil_changeIrreducible {m : ℕ} (e : Vec k m ≃ₗ[k] Vec k m)
    {G : Poly k m} (irr : Irreducible G) : Irreducible (linearPullback e.toLinearMap G) := by
  let eqv : Poly k m ≃ₐ[k] Poly k m := AlgEquiv.ofAlgHom (linearPullback e.toLinearMap)
    (linearPullback e.symm.toLinearMap)
    (by ext F : 1; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
    (by ext F : 1; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
  exact (MulEquiv.irreducible_iff eqv.toMulEquiv).mpr irr

/-- At a smooth point of the original component chosen on a nonempty
open, the hypersurface pencil has degree one less than the original
component. Its coordinates send that very point to the head axis. -/
theorem projectionPencil_smoothImageCentre {S : Set (Vec k (n+1))}
    (closed : closedCone S) (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (proj : IsProjectiveIdeal (vanishingIdeal k S)) (degree : coneDegree S d (δ+1))
    (positive : 0 < δ) :
    ∃ (p : Vec k (n+1)) (A : Vec k (n+1) →ₗ[k] Vec k (d+2)) (H : Poly k (d+2)),
      p ∈ S ∧ p ≠ 0 ∧ finrank k (curveConeTangent (vanishingIdeal k S) p) = d+1 ∧
      A p = Pi.single 0 1 ∧ Function.Surjective A ∧ H.IsHomogeneous (δ+1) ∧
      Irreducible H ∧ H.degreeOf 0 = δ ∧ A '' S = {z | eval z H = 0} ∧
      ∀ y, {x ∈ S | A x = y}.Finite := by
  obtain ⟨L,G,hom,irr,onto,cover,finite⟩ := projectionPencil_hypersurfaceImage _ proj degree (by omega)
  rw [closed.1] at cover finite
  obtain ⟨j,nj⟩ : ∃ j, pderiv j G ≠ 0 := by
    by_contra! all
    have h : C ((δ+1 : ℕ):k)*G = 0 := by
      simpa only [all,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] using hom.sum_X_mul_pderiv.symm
    exact (mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ))) irr.ne_zero) h
  have smaller : ¬G ∣ pderiv j G := by
    intro dv
    have bound := totalDegree_le_of_dvd_of_isDomain dv nj
    rw [hom.totalDegree irr.ne_zero,(show (pderiv j G).IsHomogeneous δ from hom.pderiv).totalDegree nj] at bound
    omega
  let J : Ideal (Poly k (d+2)) := Ideal.span {G}
  have _ : J.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have zeroSet : zeroLocus k J = {z | eval z G=0} := by ext z; simp [J,zeroLocus_span,aeval_eq_eval]
  have openSet : linearPullback L (pderiv j G) ∉ vanishingIdeal k S := by
    intro h
    apply smaller
    apply Ideal.mem_span_singleton.mp
    change pderiv j G ∈ J
    rw [←IsPrime.vanishingIdeal_zeroLocus (K:=k) J,zeroSet,←cover]
    rintro _ ⟨x,hx,rfl⟩
    exact (eval_linearPullback L x _).symm.trans (h x hx)
  have dim : affineDim S = ↑(d+1) := coneDimension_of_dimDegree _ proj degree
  obtain ⟨p,hp,np,good,regular⟩ := spanningSet_regularCentre prime span dim openSet
  rw [eval_linearPullback] at good
  have nz : L p ≠ 0 := by
    intro h
    have z := (show (pderiv j G).IsHomogeneous δ from hom.pderiv).eval_smul (0:k) (L p)
    rw [zero_smul,zero_pow positive.ne',zero_mul,←h] at z
    exact good z
  obtain ⟨e,center⟩ := coordinatePointFrame (L p) nz
  let H := linearPullback e.toLinearMap G
  let A := e.symm.toLinearMap.comp L
  have imageOn : L p ∈ {z | eval z G = 0} := cover ▸ Set.mem_image_of_mem L hp
  have on : eval (Pi.single 0 1) H=0 := by
    rw [show eval (Pi.single 0 1) H=eval (e (Pi.single 0 1)) G from eval_linearPullback ..,center]
    exact imageOn
  have sm : ∃ i, eval (Pi.single 0 1) (pderiv i H) ≠ 0 := by
    by_contra! all
    have t := ((singular_linearPullback_iff e.toLinearMap G (Pi.single 0 1)).mp ⟨on,all⟩).2
      (Pi.single j 1) (LinearMap.range_eq_top.mpr e.surjective ▸ Submodule.mem_top)
    rw [show e.toLinearMap (Pi.single 0 1) = L p from center] at t
    exact good (by simpa [dot,Pi.single_apply,ite_mul,gradientAt] using t)
  refine ⟨p,A,H,hp,np,regular,(congrArg e.symm center.symm).trans (e.symm_apply_apply _),
    e.symm.surjective.comp onto,homogeneous_linearPullback _ hom,projectionPencil_changeIrreducible e irr,
    projectionPencil_axisDegree (homogeneous_linearPullback _ hom) on sm,?_,?_⟩
  · ext z
    change (∃ x ∈ S, e.symm (L x) = z) ↔ eval z H = 0
    rw [show eval z H = eval (e z) G from eval_linearPullback ..]
    change _ ↔ e z ∈ {v | eval v G=0}
    rw [←cover]
    exact ⟨fun ⟨x,hx,eq⟩ ↦ ⟨x,hx,(e.apply_symm_apply _).symm.trans (congrArg e eq)⟩,
      fun ⟨x,hx,eq⟩ ↦ ⟨x,hx,(congrArg e.symm eq).trans (e.symm_apply_apply _)⟩⟩
  · intro y
    exact (finite (e y)).subset fun x hx ↦ ⟨hx.1,(e.apply_symm_apply _).symm.trans (congrArg e hx.2)⟩

end DimensionGrowth
