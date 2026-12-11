/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductor
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Reduction of the wild conductor to finite coefficients. On any
finite quotient of order invertible in the lattice ring, the averaging
projection commutes with arbitrary scalar extension, including reduction
to the residue field. -/

@[expose] public noncomputable section
open Module TensorProduct
open scoped TensorProduct ENNReal
namespace DimensionGrowth.Fourier
variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

abbrev extendLattice (S : Type*) [CommRing S] [Algebra R S] (ρ : Representation R G V) :
    Representation S G (S ⊗[R] V) := (Module.End.baseChangeHom R S V).toMonoidHom.comp ρ

theorem average_sum [Fintype G] [Invertible (Fintype.card G : R)] (ρ : Representation R G V) :
    ρ.averageMap = ⅟(Fintype.card G : R) • ∑ g, ρ g := by
  simp [Representation.averageMap,GroupAlgebra.average]

/-- Fixed vectors commute with reduction whenever the finite group
order is a unit, even if the new coefficient algebra is not flat. -/
def invariantsOfUnitOrder [Fintype G] [Invertible (Fintype.card G : R)]
    (S : Type*) [CommRing S] [Algebra R S] (ρ : Representation R G V) :
    S ⊗[R] ρ.invariants ≃ₗ[S] (extendLattice S ρ).invariants := by
  let j := ρ.invariants.subtype
  let p := ρ.isProj_averageMap.codRestrict
  let J := j.baseChange S
  let P := p.baseChange S
  have split : p.comp j = LinearMap.id := LinearMap.ext ρ.isProj_averageMap.codRestrict_apply_cod
  have splitS : P.comp J = LinearMap.id := by rw [← LinearMap.baseChange_comp,split,LinearMap.baseChange_id]
  have fixed (g : G) : (ρ g).comp j = j := LinearMap.ext fun x ↦ x.property g
  have into (x) : J x ∈ (extendLattice S ρ).invariants := by
    intro g
    exact LinearMap.congr_fun (show (ρ g).baseChange S ∘ₗ J = J by
      rw [← LinearMap.baseChange_comp,fixed]) x
  let lift := J.codRestrict _ into
  apply LinearEquiv.ofBijective lift
  constructor
  · intro x y h
    have e : J x = J y := congrArg Subtype.val h
    calc
      x = P (J x) := (LinearMap.congr_fun splitS x).symm
      _ = P (J y) := congrArg P e
      _ = y := LinearMap.congr_fun splitS y
  · intro x
    refine ⟨P x.val,Subtype.ext ?_⟩
    have ep : j.comp p = ρ.averageMap := ρ.isProj_averageMap.subtype_comp_codRestrict
    change (J.comp P) x.val = x.val
    rw [← LinearMap.baseChange_comp,ep,average_sum,LinearMap.baseChange_smul,LinearMap.smul_apply]
    have terms : (∑ g, ρ g).baseChange S = ∑ g, (ρ g).baseChange S :=
      map_sum (LinearMap.baseChangeHom R S V V) _ _
    have acts (g : G) : (ρ g).baseChange S x.val = x.val := x.property g
    rw [terms,LinearMap.sum_apply,Finset.sum_congr rfl (fun g _ ↦ acts g),Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul R,smul_smul,invOf_mul_self,one_smul]

private theorem free_invariants [Fintype G] [Invertible (Fintype.card G : R)] [IsLocalRing R]
    [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V) : Module.Free R ρ.invariants := by
  let j := ρ.invariants.subtype
  let p := ρ.isProj_averageMap.codRestrict
  have split : p.comp j = LinearMap.id := LinearMap.ext ρ.isProj_averageMap.codRestrict_apply_cod
  let : Module.Projective R ρ.invariants := Module.Projective.of_split j p split
  let : Module.Finite R ρ.invariants := Module.Finite.of_surjective p
    (fun x ↦ ⟨j x,LinearMap.congr_fun split x⟩)
  exact Module.free_of_flat_of_isLocalRing

/-- A finite quotient of a positive upper ramification group through
which the action on the lattice factors. -/
structure InertiaQuotient (ρ : Representation R G V) (I : Subgroup G) where
  H : Type
  [group : Group H]
  [finite : Fintype H]
  [unit : Invertible (Fintype.card H : R)]
  π : I →* H
  onto : Function.Surjective π
  action : Representation R H V
  factors : ∀ g : I, ρ g = action (π g)

attribute [local instance] InertiaQuotient.group InertiaQuotient.finite InertiaQuotient.unit

/-- The same finite upper-inertia quotient acts after changing the
coefficient ring. Its group order stays invertible. -/
def InertiaQuotient.extendScalars {ρ : Representation R G V} {I : Subgroup G}
    (Q : InertiaQuotient ρ I) (S : Type*) [CommRing S] [Algebra R S] : InertiaQuotient (extendLattice S ρ) I where
  H := Q.H
  group := Q.group
  finite := Q.finite
  unit := (Invertible.map (algebraMap R S) (Fintype.card Q.H : R)).copy _ (map_natCast _ _).symm
  π := Q.π
  onto := Q.onto
  action := extendLattice S Q.action
  factors h := congrArg (Module.End.baseChangeHom R S V) (Q.factors h)

/-- In residue characteristic as well as characteristic zero, an
invertible finite quotient in the middle term makes inertia invariants
exact. The end terms need no choices of inertia quotient. -/
theorem inertiaFixedCodim_exact_of_unitQuotient {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (ρ : Representation K G A) (σ : Representation K G B) (τ : Representation K G C)
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (ef : ∀ h a, f (ρ h a) = σ h (f a))
    (eg : ∀ h b, g (σ h b) = τ h (g b)) (inj : Function.Injective f) (ex : Function.Exact f g)
    (onto : Function.Surjective g) (I : Subgroup G) (Q : InertiaQuotient σ I) :
    inertiaFixedCodim σ I = inertiaFixedCodim ρ I + inertiaFixedCodim τ I := by
  apply inertiaFixedCodim_exact_of_invariantLifts ρ σ τ f g ef eg inj ex onto I
  intro w
  obtain ⟨v,hv⟩ := onto w.val
  refine ⟨⟨Q.action.averageMap v,fun h ↦ ?_⟩,?_⟩
  · change σ h.val _ = _
    rw [Q.factors h]
    exact Q.action.averageMap_invariant v (Q.π h)
  have same (a : Q.H) (_ : a ∈ Finset.univ) : g (Q.action a v) = w.val := by
    obtain ⟨h,rfl⟩ := Q.onto a
    rw [← Q.factors,eg,hv]
    exact w.property h
  change g (Q.action.averageMap v) = w.val
  rw [average_sum,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    Finset.sum_congr rfl same,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K,smul_smul,invOf_mul_self,one_smul]

private theorem codim_lattice [IsLocalRing R] [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (I : Subgroup G) (Q : InertiaQuotient ρ I)
    (S : Type*) [Field S] [Algebra R S] :
    inertiaFixedCodim (extendLattice S ρ) I = finrank R V - finrank R Q.action.invariants := by
  let := free_invariants Q.action
  have same : Representation.invariants ((extendLattice S ρ).comp I.subtype) =
      (extendLattice S Q.action).invariants := by
    ext x
    change (∀ g : I, (ρ g).baseChange S x = x) ↔ ∀ h, (Q.action h).baseChange S x = x
    simp only [Q.factors]
    constructor
    · intro fixed h
      obtain ⟨g,rfl⟩ := Q.onto h
      exact fixed g
    · exact fun fixed g ↦ fixed (Q.π g)
  rw [inertiaFixedCodim,same,← (invariantsOfUnitOrder S Q.action).finrank_eq,
    Module.finrank_baseChange,Module.finrank_baseChange]

/-- The codimension at a positive ramification group can be computed
either in characteristic zero or in the residue field of the lattice. -/
theorem inertiaFixedCodim_reduction [IsLocalRing R] [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (I : Subgroup G) (Q : InertiaQuotient ρ I)
    (K k : Type*) [Field K] [Field k] [Algebra R K] [Algebra R k] :
    inertiaFixedCodim (extendLattice K ρ) I = inertiaFixedCodim (extendLattice k ρ) I :=
  (codim_lattice ρ I Q K).trans (codim_lattice ρ I Q k).symm

open MeasureTheory EllipticArtinSchreier

/-- The actual upper-numbering integral on the geometric function field
equals its finite-coefficient version when all positive groups have
unit-order image on a finite free lattice. -/
theorem upperSwan_reduction {F : Type} [Field F] (O : ValuationSubring (GenericPoint F))
    {R V : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] [Algebra R Coeff]
    (ρ : Representation R (GeometricGroup F) V) (k : Type) [Field k] [Algebra R k]
    (finite : ∀ t : ℝ, 0 < t → Nonempty (InertiaQuotient ρ (upperAt (RatFunc F) O t))) :
    upperSwan O (extendLattice Coeff ρ) =
      ∫⁻ u : ℝ, (Set.Ioi (0:ℝ)).indicator (fun t ↦
        (inertiaFixedCodim (extendLattice k ρ) (upperAt (RatFunc F) O t) : ℝ≥0∞)) u := by
  apply lintegral_congr
  intro u
  by_cases h : 0 < u
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h),
      inertiaFixedCodim_reduction ρ _ (finite u h).some Coeff k]
  · simp [Set.indicator_of_notMem (fun hu ↦ h (Set.mem_Ioi.mp hu))]

end DimensionGrowth.Fourier
