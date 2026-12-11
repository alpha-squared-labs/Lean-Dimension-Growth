/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteGSetCover
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Descent of finite representations of the coordinate function field to
the original open of the projective line. The geometric generic fibre
keeps the action used to compute the Swan conductors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K)
  [IsOpenImmersion j] [IrreducibleSpace U]
local notation "x₀" => curveGeometricGenericPoint K j
local notation "π" => curveGenericMonodromy K j

/-- Openness of a stabilizer on the open can be tested in the original
absolute Galois group, endowed with its Krull topology. -/
theorem curveGenericMonodromy_isQuotientMap : Topology.IsQuotientMap (π) := by
  have := t2Space_etaleFundamentalGroup U (x₀)
  exact Topology.IsQuotientMap.of_surjective_continuous (curveGenericMonodromy_surjective K j) (π).continuous

variable {S W : Type} [CommRing S] [AddCommGroup W] [Module S W]
  (ρ : Representation S (GeometricGroup K) W)

/-- The linear action descends through the geometric fundamental group
exactly when the generic kernel acts trivially. -/
theorem curveGenericRepresentation_descends (unramified : (π).toMonoidHom.ker ≤ ρ.ker) :
    ∃ τ : Representation S (EtaleFundamentalGroup U (x₀)) W, τ.comp (π).toMonoidHom = ρ := by
  let q := (π).toMonoidHom
  let e := QuotientGroup.quotientKerEquivOfSurjective q (curveGenericMonodromy_surjective K j)
  let τ := (QuotientGroup.lift q.ker ρ unramified).comp e.symm.toMonoidHom
  refine ⟨τ, MonoidHom.ext fun g ↦ ?_⟩
  change QuotientGroup.lift q.ker ρ unramified (e.symm (q g)) = ρ g
  rw [← show e (QuotientGroup.mk g) = q g from rfl, e.symm_apply_apply]
  rfl

/-- A finite generic representation is the fibre of a finite étale
cover of this particular open if and only if its stabilizers are open
and it is trivial on the kernel at the geometric generic point. -/
theorem curveGenericCover_iff [Finite W] :
    (∃ (Y : FiniteEtaleOver U) (e : W ≃ (finiteEtaleFiberFunctor (x₀)).obj Y),
      ∀ g v, e (ρ g v) = (π) g • e v) ↔
    (π).toMonoidHom.ker ≤ ρ.ker ∧ ∀ v, IsOpen {g | ρ g v = v} := by
  constructor
  · rintro ⟨Y,e,he⟩
    refine ⟨?_, ?_⟩
    · intro g hg
      apply LinearMap.ext
      intro v
      apply e.injective
      rw [he, show (π) g = 1 from hg, one_smul]
      rfl
    · intro v
      let H := MulAction.stabilizer (EtaleFundamentalGroup U (x₀)) (e v)
      have op : IsOpen (H : Set (EtaleFundamentalGroup U (x₀))) :=
        EtaleFundamentalGroup.isOpen_coe_of_isOpenSubgroup (x := x₀) ⟨Y, e v, rfl⟩
      have eq : {g | ρ g v = v} = (π) ⁻¹' (H : Set _) := by
        ext g
        change ρ g v = v ↔ (π) g • e v = e v
        rw [← he, e.injective.eq_iff]
      rw [eq]
      exact op.preimage (π).continuous
  · rintro ⟨ker, op⟩
    obtain ⟨τ, factor⟩ := curveGenericRepresentation_descends K j ρ ker
    have fac (g) : τ ((π) g) = ρ g := DFunLike.congr_fun factor g
    let : MulAction (EtaleFundamentalGroup U (x₀)) W := {
      smul σ v := τ σ v
      one_smul v := LinearMap.congr_fun (map_one τ) v
      mul_smul σ γ v := LinearMap.congr_fun (map_mul τ σ γ) v }
    have stabilizers (v : W) : IsOpen (MulAction.stabilizer (EtaleFundamentalGroup U (x₀)) v : Set (EtaleFundamentalGroup U (x₀))) := by
      apply (curveGenericMonodromy_isQuotientMap K j).isOpen_preimage.mp
      change IsOpen {g | τ ((π) g) v = v}
      simpa only [fac] using op v
    obtain ⟨Y,e,he⟩ := exists_finiteEtaleOver_fiber_equiv (x₀) W stabilizers
    refine ⟨Y, e.symm, fun g v ↦ e.injective ?_⟩
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    exact (LinearMap.congr_fun (fac g) v).symm

end DimensionGrowth.Fourier
