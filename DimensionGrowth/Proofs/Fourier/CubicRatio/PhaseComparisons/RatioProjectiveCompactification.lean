/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioConicAffineModel
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactification

/-! Smooth projective compactifications with finite boundary for the two ratio curves. The curves
are the punctured ratio line of a binary cubic and the ratio conic of a six-variable regular
pencil. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.RatioChart
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
variable {k : Type} [Field k] (U : k) (hU : U≠0) (c : Bool)
local notation "S" => ratioTorusSource U c
local notation "d" => denom U c

def coordinates : (S) ≃ₐ[k] Chart (d) := by
  cases c
  · exact lineEquiv U hU
  · exact conicEquiv U hU

def schemeChart : Spec (.of (S)) ≅ parameterOpen (d) :=
  Scheme.Spec.mapIso (coordinates U hU c).symm.toRingEquiv.toCommRingCatIso.op

theorem schemeChart_over :
    (schemeChart U hU c).hom ≫ parameterStructure (d) = Spec.algebraMap k (S) := by
  change Spec.map (CommRingCat.ofHom (coordinates U hU c).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (Chart (d)))) ≫ Spec.map (CommRingCat.ofHom C) = _
  rw [←Spec.map_comp,←Spec.map_comp]
  apply Spec.map_inj.mpr
  ext a
  change (coordinates U hU c).symm (algebraMap k[X] (Chart (d)) (C a))=algebraMap k (S) a
  exact (coordinates U hU c).symm.commutes a

/-- Both original affine schemes have the projective line as a smooth
proper model, with the map defined by the inverse coordinate algebra isomorphism. -/
def compactification : TauCeti.Compactification (Spec.algebraMap k (S)) :=
  let z := parameterCompactification k (d)
  TauCeti.Compactification.ofHom ((schemeChart U hU c).hom ≫ z.j) z.p
    (by rw [Category.assoc,z.obj.ι_π,schemeChart_over])

theorem denominator_ne_zero : (d)≠0 := by
  apply mul_ne_zero X_ne_zero
  intro vanish
  have h := congrArg (Polynomial.eval 0) vanish
  cases c <;> simp at h

local notation "D" => compactification U hU c

theorem compactification_integral : IsIntegral (D).Xbar := lineIntegral k
theorem compactification_smooth : Smooth (D).p := (lineSmooth k).smooth
theorem compactification_dimension : topologicalKrullDim (D).Xbar = 1 := lineDimension k

theorem compactification_finiteBoundary [IsAlgClosed k] : ((Set.range (D).j.base)ᶜ).Finite := by
  classical
  let E := schemeChart U hU c
  let J := parameterCompactification k (d)
  have eq : Set.range (D).j.base = Set.range J.j.base := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨E.hom v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨E.inv v,congrArg J.j.base ((Scheme.homeoOfIso E).apply_symm_apply v)⟩
  rw [eq]
  have : Finite {a : k // a ∈ (d).roots} := Finite.of_injective
    (fun a : {x : k // x ∈ (d).roots} ↦ (⟨a.val,Multiset.mem_toFinset.mpr a.property⟩ : ↥(d).roots.toFinset))
    (fun _ _ eq ↦ Subtype.ext (congrArg (fun a : ↥(d).roots.toFinset ↦ (a : k)) eq))
  have fnb : Finite {x : J.Xbar // x ∉ Set.range J.j} :=
    Finite.of_surjective _ (boundaryOfRoot_bijective k (d) (denominator_ne_zero U c)).surjective
  exact @Set.toFinite _ _ fnb

end DimensionGrowth.RatioChart
