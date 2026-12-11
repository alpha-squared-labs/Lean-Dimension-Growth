/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicScrollMinors
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A linear projection from an integral spanning cone to a space with
fewer coordinates cannot be both birational with a conductor and have
normal image, since surjectivity of the coordinate ring map already
gives surjectivity on its degree-one pieces. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n d : ℕ}

/-- A conductor forces a Noetherian normal subalgebra of a domain to
contain each ambient element. All powers of its fraction have this same
denominator. -/
theorem normalSubalgebra_eq_top_of_conductor {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    (S : Subalgebra k R) [IsNoetherianRing S] [IsIntegrallyClosed S]
    (cond : ∃ b : S,b≠0 ∧ ∀ r : R,b.val*r∈S) : S=⊤ := by
  obtain ⟨b,nb,h⟩ := cond
  let K := FractionRing S
  let f := algebraMap S K
  have inj : Function.Injective f := IsFractionRing.injective S K
  have fb : f b≠0 := (map_ne_zero_iff _ inj).mpr nb
  have nz : b.val≠0 := fun zero ↦ nb (Subtype.ext zero)
  apply top_unique
  intro t _
  let W (r : R) : S := ⟨b.val*r,h r⟩
  let z := f (W t)/f b
  have almost : IsAlmostIntegral S z := by
    refine ⟨b,mem_nonZeroDivisors_of_ne_zero nb,fun j ↦ ⟨W (t^j),?_⟩⟩
    rw [Algebra.smul_def]
    change f (W (t^j))=f b*(f (W t)/f b)^j
    rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero j fb),←map_pow,←map_mul,←map_pow,←map_mul]
    apply congrArg f
    apply Subtype.ext
    change (b.val*t^j)*b.val^j=b.val*(b.val*t)^j
    rw [mul_pow]; ring
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff K).mp inferInstance almost.isIntegral
  have eq : a*b=W t := inj ((f.map_mul a b).trans ((eq_div_iff fb).mp ha))
  have value : a.val*b.val=b.val*t := congrArg Subtype.val eq
  exact (mul_left_cancel₀ nz ((mul_comm b.val a.val).trans value)) ▸ a.property

/-- The first Hilbert value equals the number of ambient coordinates
when the point set of the projective ideal spans. -/
theorem spanningCone_hilbertOne [Infinite k] (I : Ideal (Poly k n))
    (span : Submodule.span k (zeroLocus k I)=⊤) : hilbertFunction I 1=n := by
  obtain ⟨E,marks⟩ := MinimalCurve.coordinatePointFrame span
  rw [←linearChangeIdeal_hilbert E I 1]
  exact MinimalCurve.axisHilbertOne _ (fun i ↦ (linearChangeIdeal_points E I _).mpr (marks i))

/-- When the projection is birational and there are fewer target
coordinates, its actual homogeneous image ring fails to be normal. -/
theorem spanningProjection_notNormal [Infinite k] (J : Ideal (Poly k n)) (pj : IsProjectiveIdeal J)
    (span : Submodule.span k (zeroLocus k J)=⊤) (M : Matrix (Fin m) (Fin n) ℤ) (short : m<n)
    (cond : ∃ b : projectionAlgebra J (projectionForms M), b≠0 ∧ ∀ z : Poly k n ⧸ J,
      b.val*z∈projectionAlgebra J (projectionForms M)) :
    ¬IsIntegrallyClosed (Poly k m ⧸ RingHom.ker (projectionMap J M).toRingHom) := by
  intro normal
  let : J.IsPrime := pj.2.1
  let R := Poly k n ⧸ J
  let φ := projectionMap J M
  let S := φ.range
  let : IsIntegrallyClosed (Poly k m ⧸ RingHom.ker φ) := normal
  let : IsNoetherianRing S := isNoetherianRing_of_surjective _ _ φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective
  let : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv (Ideal.quotientKerEquivRange φ).toRingEquiv
  rw [←projectionMap_range] at cond
  have top := normalSubalgebra_eq_top_of_conductor S cond
  let H := homogeneousSubmodule (Fin n) k 1
  let V := (homogeneousSubmodule (Fin m) k 1).map φ.toLinearMap
  let q := Ideal.Quotient.mkₐ k J
  have onto : H.map q.toLinearMap≤V := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg⟩ := (show q f∈S from top ▸ Set.mem_univ _)
    refine ⟨homogeneousComponent 1 g,homogeneousComponent_mem ..,?_⟩
    have eq := quotient_component_eq pj.1 1 (show Ideal.Quotient.mk J (aeval (projectionForms M) g)=Ideal.Quotient.mk J f from hg)
    rw [subst_component,homogeneousComponent_eq_self hf] at eq
    exact eq
  have cap := (Submodule.finrank_mono onto).trans (Submodule.finrank_map_le φ.toLinearMap (homogeneousSubmodule (Fin m) k 1))
  change hilbertFunction J 1≤_ at cap
  rw [spanningCone_hilbertOne J span,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_one_right] at cap
  exact short.not_ge cap

/-- Every nondegenerate integral cubic of codimension two has a finite
birational linear projection onto an explicitly nonnormal irreducible
cubic hypersurface. The matrix has the original bounded integer entries. -/
theorem minimalCubic_nonnormalProjection [IsAlgClosed k] [CharZero k] (I : Ideal (Poly k (d+3)))
    (pi : IsProjectiveIdeal I) (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3) :
    ∃ (M : Matrix (Fin (d+2)) (Fin (d+3)) ℤ) (F : Poly k (d+2)),
      (∀ i j,(M i j).natAbs≤3) ∧ Module.Finite (projectionAlgebra I (projectionForms M)) (Poly k (d+3) ⧸ I) ∧
      (∃ b : projectionAlgebra I (projectionForms M), b≠0 ∧ ∀ z : Poly k (d+3) ⧸ I,
        b.val*z∈projectionAlgebra I (projectionForms M)) ∧
      RingHom.ker (projectionMap I M).toRingHom=Ideal.span {F} ∧ geoForm 3 F ∧
      ¬IsIntegrallyClosed (Poly k (d+2) ⧸ Ideal.span {F}) := by
  let _ : I.IsPrime := pi.2.1
  have geom := conePrime_map_algClosed (algebraMap k (Alg k)) I
  obtain ⟨M,bound,finite,cond⟩ := boundedBirationalProjection I pi geom degree (by omega)
  obtain ⟨F,ker,form⟩ := finiteProjection_equation I pi geom degree M finite cond
  exact ⟨M,F,bound,finite,cond,ker,form,ker ▸ spanningProjection_notNormal I pi span M (by omega) cond⟩

end DimensionGrowth
