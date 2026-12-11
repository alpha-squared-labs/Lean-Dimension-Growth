/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperGlobalSections
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFirstKummer
import Mathlib.GroupTheory.Index

/-! Finiteness of first compact cohomology at precision two is
equivalent to finiteness of the ordinary Picard two-torsion of the
proper geometric curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
local notation "M" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "L" => compactConstantLocalization j M

/-- The long exact sequence in degrees zero and one transfers finiteness
across a quotient with finite global sections and vanishing first cohomology. -/
theorem finite_first_iff_of_boundary {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{0})}
    (short : S.ShortExact) (h₀ : Finite (Sheaf.H.{0} S.X₃ 0)) (h₁ : Subsingleton (Sheaf.H.{0} S.X₃ 1)) :
    Finite (Sheaf.H.{0} S.X₁ 1) ↔ Finite (Sheaf.H.{0} S.X₂ 1) := by
  let f := Sheaf.H.map S.f 1
  let g := Sheaf.H.δ short 0 1 rfl
  have sur : Function.Surjective f := fun x ↦ Sheaf.H.longSequence_exact₂ short x (h₁.elim _ 0)
  constructor
  · intro h
    exact Finite.of_surjective _ sur
  · intro h
    have eq : f.ker = g.range := AddSubgroup.ext fun x ↦
      (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁' short 0 1 rfl) x
    have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
    exact f.finite_iff_finite_ker_range.mpr ⟨eq ▸ inferInstance,inferInstance⟩

variable {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [Finite {x : X // x ∉ Set.range j}]

include f in
/-- The finite geometric boundary quotient has finite binary sections and
vanishing first cohomology. -/
theorem finiteBoundary_zeroOne :
    Finite (Sheaf.H.{0} (L).X₃ 0) ∧ Subsingleton (Sheaf.H.{0} (L).X₃ 1) := by
  classical
  let Z : Set X := (Set.range j)ᶜ
  have closed : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  let : Finite Z := inferInstanceAs (Finite {x : X // x ∉ Set.range j})
  let := Fintype.ofFinite Z
  have pc (x : Z) : IsClosed {(x : X)} := by
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := x))
  let p (x : Z) := pointOfClosedPoint f x.val (pc x)
  let (x : Z) : IsClosedImmersion (p x) := isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp f x.val (pc x))
  let Φ (i : Z) := Scheme.pointSmallEtale (p i)
  let A (i : Z) := (Φ i).sheafFiber.obj (L).X₃
  let B (i : Z) := (Φ i).skyscraperSheaf (A i)
  have distinct : Function.Injective (fun i ↦ p i default) := fun _ _ h ↦ Subtype.ext (by simpa [p] using h)
  have support (x : X) (h : ∀ i : Z, x ≠ p i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (L).X₃) := by
    apply compactConstantLocalization_zero_on_open
    rw [geometricPoint_image]
    by_contra hx
    exact h ⟨x,hx⟩ (pointOfClosedPoint_apply ..).symm
  have := punctureGerms_isIso p (L).X₃ distinct support
  let iso : (L).X₃ ≅ ∏ᶜ B := asIso (punctureGerms p (L).X₃)
  have fin (i : Z) : Finite (A i) := by
    let π := (Φ i).sheafFiber.map (L).g
    have : Epi π := ((compactConstantLocalization_shortExact j M).map_of_exact (Φ i).sheafFiber).epi_g
    let e := (Φ i).sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))
    have : Finite ↑(((Φ i).sheafFiber (A := AddCommGrpCat.{0})).obj (L).X₂) :=
      Finite.of_equiv (ZMod 2) e.symm.addCommGroupIsoToAddEquiv.toEquiv
    exact Finite.of_surjective _ ((AddCommGrpCat.epi_iff_surjective π).mp inferInstance)
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let H := Sheaf.functorH.{0} X.smallEtaleTopology 0
  have term (i : Z) : Finite (H.obj (B i)) :=
    Finite.of_equiv (A i) (((Sheaf.H.equiv₀ (B i) t).trans (skyscraperBaseSection p A i)).symm.toEquiv)
  have : PreservesLimit (Discrete.functor B) H := preservesProduct_of_preservesBiproduct H
  let e := H.mapIso iso ≪≫ PreservesProduct.iso H B ≪≫
    limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone (fun i : Z ↦ H.obj (B i)))
  have h₀ : Finite (Sheaf.H.{0} (L).X₃ 0) :=
    @Finite.of_injective _ (∀ i : Z, H.obj (B i)) (inferInstanceAs (Finite (∀ i : Z, H.obj (B i)))) _
      e.addCommGroupIsoToAddEquiv.injective
  have h₁ : Subsingleton (Sheaf.H.{0} (L).X₃ 1) := by
    exact ((Sheaf.functorH.{0} X.smallEtaleTopology 1).mapIso iso).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
      (boundaryProduct_positiveCohomology Φ A 0)
  exact ⟨h₀, h₁⟩

include f in
/-- A finite boundary over geometric constants contributes only finite
binary data in degree zero. -/
theorem finiteBoundary_compactFirst_iff :
    Finite (compactCohomology j (constantModTwoModule U) 1) ↔
      Finite (Sheaf.H.{0} (constantModTwoAbelian X) 1) := by
  obtain ⟨h₀, h₁⟩ := finiteBoundary_zeroOne j f
  exact finite_first_iff_of_boundary (compactConstantLocalization_shortExact j M) h₀ h₁

theorem compactFirst_finite_iff_picardTwoTorsion [IsIntegral X] [IsProper f] [NeZero (2 : k)] :
    Finite (compactCohomology j (constantModTwoModule U) 1) ↔
      Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits X) 1) 2).ker :=
  (finiteBoundary_compactFirst_iff j f).trans (properModTwoFirstPicardTorsion X f).toEquiv.finite_iff

end DimensionGrowth.EtaleCompactSections
