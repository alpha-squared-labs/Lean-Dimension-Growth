/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterFlat
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Subadditivity at a step of compact-support excision. Exactness at
each binary precision passes through inverse limit when the first
groups are finite and then through the actual character specialization. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] (C : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{0} R))

/-- Exactness in the middle follows by taking compatible preimages in
finite nonempty fibres. The transition maps can be arbitrary. -/
theorem finiteTower_exact (levels : ∀ j, (C.map ((evaluation _ _).obj j)).Exact)
    [∀ j, Finite (C.X₁.obj j)] : (C.map lim).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro y zero
  let A := C.X₁
  let B := C.X₂
  let f := C.f
  let ys (i) := limit.π B i y
  have lift (j) : ∃ x, f.app j x = ys j := by
    apply (ShortComplex.moduleCat_exact_iff _).mp (levels j)
    change C.g.app j (limit.π B j y) = 0
    exact (ConcreteCategory.congr_hom (limMap_π C.g j) y).symm.trans
      ((congrArg (limit.π C.X₃ j) zero).trans (map_zero _))
  let T : ℕᵒᵖ ⥤ Type := {
    obj i := {x : A.obj i // f.app i x = ys i}
    map := fun {i j} u ↦ ↾fun x ↦ ⟨A.map u x.val,by
      change (A.map u ≫ f.app j) x.val = _
      rw [f.naturality]
      change B.map u (f.app i x.val) = _
      rw [x.property]
      exact ConcreteCategory.congr_hom (limit.w B u) y⟩
    map_id := fun i ↦ by ext x; exact ConcreteCategory.congr_hom (A.map_id i) x.val
    map_comp := fun u v ↦ by ext x; exact ConcreteCategory.congr_hom (A.map_comp u v) x.val }
  have : ∀ i, Finite (T.obj i) := fun i ↦ inferInstanceAs (Finite {x : C.X₁.obj i // f.app i x = ys i})
  have : ∀ i, Nonempty (T.obj i) := fun i ↦ ⟨⟨_,(lift i).choose_spec⟩⟩
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system T
  let a : (A ⋙ forget _).sections := ⟨fun i ↦ (s i).val,fun u ↦ congrArg Subtype.val (hs u)⟩
  let l := isLimitOfPreserves (forget (ModuleCat R)) (limit.isLimit A)
  let x := (Types.isLimitEquivSections l).symm a
  refine ⟨x,Concrete.limit_ext B _ _ fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (limMap_π f i) x).trans
    ((congrArg (f.app i) (Types.isLimitEquivSections_symm_apply l a i)).trans (s i).property)

private theorem rank_of_exact {L : Type} [Field L] (V : ShortComplex (ModuleCat.{0} L)) (h : V.Exact)
    [Module.Finite L V.X₁] [Module.Finite L V.X₃] :
    Module.Finite L V.X₂ ∧ finrank L V.X₂ ≤ finrank L V.X₁ + finrank L V.X₃ := by
  let f := V.f.hom
  let g := V.g.hom
  have eq : g.ker = LinearMap.range f := h.moduleCat_range_eq_ker.symm
  have : Module.Finite L g.ker := eq ▸ inferInstanceAs (Module.Finite L (LinearMap.range f))
  have : Module.Finite L (V.X₂ ⧸ g.ker) := Module.Finite.equiv g.quotKerEquivRange.symm
  have mid : Module.Finite L V.X₂ := Module.Finite.of_submodule_quotient g.ker
  have sum := g.finrank_range_add_finrank_ker
  rw [eq] at sum
  have left := LinearMap.finrank_range_le f
  have right := Submodule.finrank_le (LinearMap.range g)
  exact ⟨mid,by omega⟩

variable {k : Type} [Field k] [Fintype k]

/-- At one degree of an open/closed compact excision sequence the
middle specialized rank is bounded by the sum of both outer ranks. -/
theorem specializedExcision_finrank (C : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k)))
    (levels : ∀ j, (C.map ((evaluation _ _).obj j)).Exact) [∀ j, Finite (C.X₁.obj j)]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let V := (C.map lim).map (ModuleCat.extendScalars (specialize k ι ψ))
    Module.Finite Coeff V.X₁ → Module.Finite Coeff V.X₃ →
      Module.Finite Coeff V.X₂ ∧ finrank Coeff V.X₂ ≤ finrank Coeff V.X₁ + finrank Coeff V.X₃ := by
  intro V _ _
  exact rank_of_exact V (specialize_map_exact k ι ψ _ (finiteTower_exact C levels))

end DimensionGrowth.BettiPhaseGraph
