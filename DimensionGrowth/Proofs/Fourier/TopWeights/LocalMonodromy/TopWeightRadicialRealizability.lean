/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightRealizabilityRestriction
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.UniversalHomeomorphismEquivalence

/-! Descent of real Frobenius companions across a finite universal
homeomorphism over a finite field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

variable {k : Type} [Field k] [Fintype k] {S T : Scheme.{0}} [ConnectedSpace S] [ConnectedSpace T]
  (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : T ⟶ S) [IsFinite g] [UniversalHomeomorphism g]
  (x : GeometricPoint S) (u : GeometricPoint T)
  (P : finiteEtaleFiberFunctor (u.map g) ≅ finiteEtaleFiberFunctor x)
local notation "π" => (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g u).toMonoidHom
local notation "Fr" h:arg v:arg y:arg => geometricFrobeniusFamily (h) (v) (y)

local instance : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp inferInstance).2

/-- The purely inseparable extension of finite residue fields at a closed
point has degree one. -/
theorem residueFieldMapDegree_of_universallyInjective {k : Type} [Field k] [Fintype k]
    {S T : Scheme.{0}} (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (g : T ⟶ S) [LocallyOfFiniteType g] [UniversallyInjective g] (a : closedPoints T) :
    residueFieldMapDegree g a = 1 := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace f
  have closed := g.closedPoints_subset_preimage_closedPoints a.property
  have : Finite (S.residueField (g a.val)) := finite_residueField f _ closed
  have : Finite (T.residueField a.val) := finite_residueField (g ≫ f) _ a.property
  let := (g.residueFieldMap a.val).hom.toAlgebra
  have pair : Function.Injective g ∧ ∀ a, (g.residueFieldMap a).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective g).out 1 3).mp (inferInstance : UniversallyInjective g)
  have : IsPurelyInseparable (S.residueField (g a.val)) (T.residueField a.val) := pair.2 a.val
  have : Module.Finite (S.residueField (g a.val)) (T.residueField a.val) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (S.residueField (g a.val)) (T.residueField a.val) := Algebra.IsAlgebraic.of_finite _ _
  have : PerfectField (S.residueField (g a.val)) := PerfectField.ofFinite
  exact Module.finrank_of_bijective_algebraMap (IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _)

omit [ConnectedSpace S] [ConnectedSpace T] in
include f in
/-- A finite universal homeomorphism induces a residue field isomorphism at closed points. -/
theorem residueFieldMapDegree_of_finiteUniversalHomeomorphism (a : closedPoints T) :
    residueFieldMapDegree g a = 1 := by
  have : UniversallyInjective g := ((universalHomeomorphism_iff_integral_universallyInjective_surjective g).mp inferInstance).2.1
  exact residueFieldMapDegree_of_universallyInjective f g a

/-- A companion descends and ascends along the radicial change of base
used to obtain a generically smooth family. Every closed point retains
its original Frobenius polynomial, for arbitrary geometric base points. -/
theorem iotaRealizable_iff_of_finiteUniversalHomeomorphism {r : ℕ} (ι : ℚ_[2] →+* ℂ)
    (ρ : EtaleFundamentalGroup S x →* GL (Fin r) ℚ_[2]) :
    IsIotaRealizable (g ≫ f) u ι (ρ.comp (π)) ↔ IsIotaRealizable f x ι ρ := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace f
  have closed (a : closedPoints T) := g.closedPoints_subset_preimage_closedPoints a.property
  let atImage (a : closedPoints T) : closedPoints S := ⟨g a.val,closed a⟩
  have poly {m : ℕ} (σ : EtaleFundamentalGroup S x →* GL (Fin m) ℚ_[2]) (a : closedPoints T) :
      ((σ.comp (π)) (Fr (g ≫ f) u a)).val.charpoly = (σ (Fr f x (atImage a))).val.charpoly := by
    rw [coefficientCharpoly_pullback_pow f (g ≫ f) g x u P σ a (closed a),
      residueFieldMapDegree_of_finiteUniversalHomeomorphism f g a,pow_one]
  obtain ⟨e,he⟩ := fundamentalGroupContinuousMulEquivOfUniversalHomeomorphism g u
  let δ := e.trans (etaleFundamentalGroupContinuousMulEquiv P)
  have same (a : EtaleFundamentalGroup T u) : δ a = (π) a := congrArg (etaleFundamentalGroupMulEquiv P) (he a)
  constructor
  · rintro ⟨m,τ,ct,re⟩
    let σ := τ.comp δ.symm.toMulEquiv.toMonoidHom
    have back : σ.comp (π) = τ := by
      apply MonoidHom.ext
      intro a
      change τ (δ.symm ((π) a)) = _
      rw [←same,δ.symm_apply_apply]
    refine ⟨m,σ,ct.comp δ.symm.continuous,?_⟩
    intro y i
    have home := UniversalHomeomorphism.universally_isHomeomorph (f := g) _ _ _ IsPullback.of_id_snd
    obtain ⟨a,ha⟩ := home.surjective y.val
    have point : g ⁻¹' ({y.val} : Set S) = {a} := by
      ext z
      exact (home.injective.eq_iff' ha)
    have ca : IsClosed ({a} : Set T) := point ▸ y.property.preimage g.continuous
    let v : closedPoints T := ⟨a,ca⟩
    have image : atImage v = y := Subtype.ext ha
    rw [←image,←poly ρ v,←poly σ v,back]
    exact re v i
  · rintro ⟨m,τ,ct,re⟩
    have ctπ : Continuous (π) := (continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap g u).continuous
    refine ⟨m,τ.comp (π),ct.comp ctπ,?_⟩
    intro a i
    rw [poly ρ a,poly τ a]
    exact re (atImage a) i

end DimensionGrowth
