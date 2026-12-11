/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionSectionRadicals
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientSectionLifting
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-! A plane section of a hypersurface and the corresponding three-space
section of its finite birational source, with the actual graph coordinates. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n m a r : ℕ}

omit [IsAlgClosed k] in
private theorem sectionCut_points (I : Ideal (Poly k n)) (f : Fin r → Poly k n) (x : Vec k n) :
    x ∈ zeroLocus k (I ⊔ Ideal.span (Set.range f)) ↔ x ∈ zeroLocus k I ∧ ∀ j, eval x (f j) = 0 := by
  change I ⊔ Ideal.span (Set.range f) ≤ RingHom.ker (eval x) ↔ _
  rw [sup_le_iff,Ideal.span_le]
  apply and_congr_right'
  constructor
  · exact fun h i ↦ h (Set.mem_range_self i)
  · rintro h _ ⟨j,rfl⟩
    exact h j

omit [IsAlgClosed k] in
private theorem linearImage_primeIdeal (L : Vec k a →ₗ[k] Vec k n) (T : Set (Vec k a))
    (prime : (vanishingIdeal k T).IsPrime) : (vanishingIdeal k (L '' T)).IsPrime := by
  have eq : vanishingIdeal k (L '' T) = (vanishingIdeal k T).comap (linearPullback L).toRingHom := by
    ext f
    constructor
    · exact fun hf x hx ↦ (eval_linearPullback L x f).trans (hf _ ⟨x,hx,rfl⟩)
    · rintro hf _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback L x f).symm.trans (hf x hx)
  exact eq ▸ prime.comap _

omit [IsAlgClosed k] in
private theorem linearImage_dimension_of_injective (L : Vec k a →ₗ[k] Vec k n) (inj : Function.Injective L)
    (T : Set (Vec k a)) : affineDim (L '' T) = affineDim T := by
  obtain ⟨U,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left x : U (L x) = x := DFunLike.congr_fun inv x
  exact (linearImage_dimension_le T _ U L (by rintro _ ⟨x,hx,rfl⟩; rwa [left])
    (by rintro _ ⟨x,_,rfl⟩; rw [left])).antisymm
    (linearImage_dimension_le _ T L U (fun x hx ↦ ⟨x,hx,rfl⟩) (fun x _ ↦ left x))

/-- Restricting an ambient set to coordinates on a subspace keeps the
prime radical of its complete ambient intersection with that subspace. -/
theorem integralSection_of_ambientIntersection (I : Ideal (Poly k n)) (U : Vec k 4 →ₗ[k] Vec k n)
    (inj : Function.Injective U) (T : Set (Vec k n)) (prime : (vanishingIdeal k T).IsPrime)
    (cut : ∀ x, x∈T ↔ x∈zeroLocus k I ∧ x∈LinearMap.range U) :
    (I.map (linearPullback U).toRingHom).radical.IsPrime := by
  let J := (I.map (linearPullback U).toRingHom).radical
  obtain ⟨V,inv⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left x : V (U x) = x := DFunLike.congr_fun inv x
  have eq : zeroLocus k J = V '' T := by
    ext x
    rw [SpanningCubicProjection.radicalSection_points]
    constructor
    · intro hx
      exact ⟨U x,(cut _).mpr ⟨hx,LinearMap.mem_range_self _ _⟩,left _⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨on,x,rfl⟩ := (cut _).mp hz
      rwa [left]
  have result := linearImage_primeIdeal V T prime
  rw [← eq,vanishingIdeal_zeroLocus_eq_radical,Ideal.radical_idem] at result
  exact result

/-- The graph of a three-dimensional vector space has the stated number
of independent linear equations in the original target coordinates. -/
private def graphSectionEquation (e : Fin 3 ⊕ Fin r ≃ Fin m) (W : Vec k (3*r)) (j : Fin r) : Poly k m :=
  (∑ i : Fin 3, C (W (finProdFinEquiv (i,j))) * X (e (.inl i))) - X (e (.inr j))

omit [IsAlgClosed k] in
private theorem graphSectionEquation_zero (e : Fin 3 ⊕ Fin r ≃ Fin m) (W : Vec k (3*r)) (x : Vec k m) :
    (∀ j, eval x (graphSectionEquation e W j) = 0) ↔ x ∈ LinearMap.range (chartSectionMap e W) := by
  rw [← SetLike.mem_coe,chartSectionMap_range]
  simp only [graphSectionEquation,map_sub,map_sum,map_mul,eval_C,eval_X,sub_eq_zero]
  exact forall_congr' fun j ↦ by simp only [mul_comm]

/-- Choose the conductor once. For any plane in the image hypersurface
whose equation is irreducible and which meets that open, the complete
inverse-image three-space has an irreducible section in its own coordinates. -/
theorem finiteBirational_planeSection {I : Ideal (Poly k n)} [I.IsPrime]
    (L : Vec k n →ₗ[k] Vec k m) (G : Poly k m)
    (kernel : let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback L)
      RingHom.ker ψ.toRingHom = Ideal.span {G})
    (finite : let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback L)
      Module.Finite ψ.range (Poly k n ⧸ I))
    (conductor : let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback L)
      ∃ b : ψ.range, b ≠ 0 ∧ ∀ x : Poly k n ⧸ I, b.val*x ∈ ψ.range) :
    ∃ H : Poly k m, ¬ G ∣ H ∧ ∀ {r : ℕ} (e : Fin 3 ⊕ Fin r ≃ Fin m) (W : Vec k (3*r)),
      let V := chartSectionMap e W
      Irreducible (linearPullback V G) → ¬ linearPullback V G ∣ linearPullback V H →
      ((2+r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly k n ⧸ I) →
      ∀ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U → (∀ x, x∈LinearMap.range U ↔ L x∈LinearMap.range V) →
        (I.map (linearPullback U).toRingHom).radical.IsPrime := by
  let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback L)
  obtain ⟨H,nonzero,lift⟩ := finiteProjection_sectionRadical I (linearPullback L) finite conductor
  change RingHom.ker ψ.toRingHom = Ideal.span {G} at kernel
  refine ⟨H,fun dv ↦ nonzero (kernel.symm ▸ Ideal.mem_span_singleton.mpr dv),?_⟩
  intro r e W V irr avoid room U inj cartesian
  let f := graphSectionEquation e W
  let P := Ideal.span {linearPullback V G}
  let _ : P.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let T := zeroLocus k P
  let J := RingHom.ker ψ.toRingHom ⊔ Ideal.span (Set.range f)
  have onT (y) : y ∈ T ↔ eval (V y) G = 0 := by
    change y ∈ zeroLocus k (Ideal.span {_}) ↔ _
    simp only [zeroLocus_span,Set.mem_ofPred_eq,Set.mem_singleton_iff,forall_eq,aeval_eq_eval,eval_linearPullback]
  have image : zeroLocus k J = V '' T := by
    ext x
    rw [sectionCut_points,kernel,graphSectionEquation_zero]
    have on (z) : z ∈ zeroLocus k (Ideal.span {G}) ↔ eval z G = 0 := by simp [zeroLocus_span,aeval_eq_eval]
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,(onT y).mpr ((on _).mp hx),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(on _).mpr ((onT y).mp hy),LinearMap.mem_range_self _ _⟩
  have radical : vanishingIdeal k (V '' T) = J.radical := image ▸ vanishingIdeal_zeroLocus_eq_radical J
  have idT : vanishingIdeal k T = P := IsPrime.vanishingIdeal_zeroLocus P
  have prime : J.radical.IsPrime := radical ▸ linearImage_primeIdeal V T (idT.symm ▸ (inferInstance : P.IsPrime))
  have hypDim := affineHypersurface_dimension (linearPullback V G) irr.ne_zero irr.not_isUnit
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at hypDim
  have dimT : affineDim T = 2 := by
    rw [affineDim,idT]
    exact le_antisymm ((ENat.WithBot.add_le_add_natCast_right_iff (c:=1)).mp (by norm_num; exact hypDim.le))
      ((ENat.WithBot.add_le_add_natCast_right_iff (c:=1)).mp (by norm_num; exact hypDim.ge))
  have dimJ : ringKrullDim (Poly k m ⧸ J.radical) = 2 := by
    rw [← radical]
    exact (linearImage_dimension_of_injective V (chartSectionMap_injective e W) T).trans dimT
  have outside : H ∉ J.radical := by
    intro h
    apply avoid
    apply Ideal.mem_span_singleton.mp
    change linearPullback V H ∈ P
    rw [← idT]
    exact fun x hx ↦ (eval_linearPullback V x H).trans ((radical.symm ▸ h : H ∈ vanishingIdeal k (V '' T)) _ ⟨x,hx,rfl⟩)
  let C := I ⊔ Ideal.span (Set.range fun j ↦ linearPullback L (f j))
  have up : C.radical.IsPrime := lift f prime dimJ room outside
  apply integralSection_of_ambientIntersection I U inj (zeroLocus k C) (by rw [vanishingIdeal_zeroLocus_eq_radical]; exact up)
  intro x
  rw [sectionCut_points,cartesian,←graphSectionEquation_zero]
  exact and_congr_right' (forall_congr' fun j ↦ by rw [eval_linearPullback])

end DimensionGrowth
