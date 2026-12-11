/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingSmoothOpen
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilSmoothLocus
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilTrait

/-! The actual geometric special and generic members of a family on the
parameter line, over the completed geometric trait T ↦ t+s. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleNearbyCycles EtaleCompactSections EtaleCompactSections.HenselianPoint
open scoped PowerSeries
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
local notation "A" => PowerSeries Ω
local notation "T" => Spec (.of A)
local notation "tmap" t:arg => trait (k := k) t

instance geometricTrait_strictlyHenselian : StrictlyHenselianLocalRing (PowerSeries Ω) := by
  have : HenselianLocalRing A := traitHenselian (Ω := Ω)
  have : IsAlgClosed (ResidueField A) := traitResidueClosed (Ω := Ω)
  exact { ‹HenselianLocalRing A›, (inferInstance : IsSepClosed (ResidueField A)) with }

omit [IsAlgClosed Ω] in
/-- The closed point of the completed trait with its chosen residue-field identification. -/
def traitClosedParameter : Spec (.of Ω) ⟶ T :=
  Spec.map (CommRingCat.ofHom (PowerSeries.residueFieldOfPowerSeries (k := Ω)).toRingHom) ≫ localClosedPoint (.of A)

omit [IsAlgClosed Ω] in
theorem traitClosedParameter_apply : traitClosedParameter (Ω := Ω) default = closedPoint A := by
  exact (congrArg (localClosedPoint (.of A)) (Subsingleton.elim _ default)).trans (localClosedPoint_apply (.of A))

omit [IsAlgClosed Ω] in
theorem traitClosedParameter_comp (t : Ω) :
    traitClosedParameter ≫ tmap t = pencilFieldParameter (k := k) t := by
  unfold traitClosedParameter localClosedPoint trait pencilFieldParameter
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (traitMap_closed (k := k) t))

/-- A geometric generic parameter of the same trait. -/
def traitGenericParameter : GeometricPoint T where
  residueField := AlgebraicClosure (FractionRing A)
  hom := geometricLift (Ω := Ω)

variable {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of (_root_.Polynomial k))) (t : Ω)
local notation "t₀" => pencilFieldParameter (k := k) t
local notation "Y₀" => pullback π (t₀)
local notation "XT" => pullback π (tmap t)
local notation "fT" => pullback.snd π (tmap t)
local notation "η" => traitGenericParameter (Ω := Ω)
local notation "jT" => pullback.snd (η).hom (fT)

/-- The given geometric parameter fibre maps canonically to the trait family. -/
def traitSpecialMember : (Y₀) ⟶ (XT) := pullback.lift (pullback.fst π (t₀)) (pullback.snd π (t₀) ≫ traitClosedParameter)
  (by rw [Category.assoc,traitClosedParameter_comp,pullback.condition])

variable (n : ℕ) [NeZero n]
local notation "C" => (constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} (ZMod n))).obj (ModuleCat.of (ZMod n) (ZMod n))

/-- Vanishing on the regular locus with a cyclic coefficient module over the original scalars. -/
theorem geometricTrait_regular_vanishing_of_cyclic {R : Type} [CommRing R] (N : ModuleCat.{0} R) [Finite N] (e : N ≃+ ZMod n) [Flat π] [LocallyOfFinitePresentation π]
    (acyclic : IsUniversallyLocallyAcyclic (π.smoothLocus.ι ≫ π))
    (prime : ringChar Ω = 0 ∨ n.Coprime (ringChar Ω))
    (x : ↥(Y₀ : Scheme.{0})) (hx : x ∈ regularLocus (Y₀)) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((vanishing (jT) (traitSpecialMember π t) ((constantSheaf _ (ModuleCat.{0} R)).obj N)).homology q)) := by
  let s := geometricPoint x
  let E := SeparableClosure ((Y₀).residueField x)
  let : Algebra Ω E := (Spec.preimage (s ≫ pullback.snd π (t₀))).hom.toAlgebra
  have hc : ringChar E = 0 ∨ n.Coprime (ringChar E) := by rwa [← Algebra.ringChar_eq Ω E]
  apply traitMember_vanishingStalk_zero_of_open_of_cyclic (IsPullback.of_hasPullback π (tmap t)) (η)
    (IsPullback.of_hasPullback (η).hom (fT)) (traitSpecialMember π t) s n N e π.smoothLocus acyclic _ _ hc q
  · simpa only [Category.assoc,traitSpecialMember,pullback.lift_fst,Scheme.Hom.comp_apply,s,geometricPoint_image]
      using (fieldFibre_regular_iff_mem_smoothLocus π (t₀) x).mp hx
  · simp only [Category.assoc,traitSpecialMember,pullback.lift_snd,Scheme.Hom.comp_apply]
    exact (congrArg traitClosedParameter (Subsingleton.elim _ default)).trans traitClosedParameter_apply

/-- At every regular point of the actual geometric member, the smooth-open
case of Stacks 0GJQ gives vanishing of the original finite-coefficient cone
after the completed change of parameter. -/
theorem geometricTrait_regular_vanishing [Flat π] [LocallyOfFinitePresentation π]
    (acyclic : IsUniversallyLocallyAcyclic (π.smoothLocus.ι ≫ π))
    (prime : ringChar Ω = 0 ∨ n.Coprime (ringChar Ω))
    (x : ↥(Y₀ : Scheme.{0})) (hx : x ∈ regularLocus (Y₀)) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((vanishing (jT) (traitSpecialMember π t) (C)).homology q)) :=
  geometricTrait_regular_vanishing_of_cyclic π t n (ModuleCat.of (ZMod n) (ZMod n)) (AddEquiv.refl _) acyclic prime x hx q

end DimensionGrowth.Katz.ProjectivePencil
