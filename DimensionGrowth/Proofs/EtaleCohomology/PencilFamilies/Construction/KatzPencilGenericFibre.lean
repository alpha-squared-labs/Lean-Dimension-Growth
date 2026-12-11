/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSectionRing
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Localization

/-! Degree-zero flat base change on the generic fibre in Katz, Lemma 9. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Ample
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Flat base change of ordinary sections with scalars in the given rings
of the two affine bases. -/
theorem flatBaseChange_sections {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (flat : (algebraMap R S).Flat) {X Y : Scheme.{0}} (p : Y ⟶ X)
    (f' : Y ⟶ Spec (.of S)) (f : X ⟶ Spec (.of R))
    (square : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [CompactSpace X] [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] :
    let G := (Scheme.Modules.pullback p).obj F
    letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    letI := Module.compHom Γ(G, ⊤) ((Scheme.ΓSpecIso (.of S)).inv ≫ f'.appTop).hom
    Nonempty ((S ⊗[R] Γ(F, ⊤)) ≃ₗ[S] Γ(G, ⊤)) := by
  have ht {A B : Scheme.{0}} (m : A ⟶ B) : m.appLE ⊤ ⊤ (le_preimage_top m ⊤) = m.appTop := Scheme.Hom.appLE_preimage_self m ⊤
  let φ := CommRingCat.ofHom (algebraMap R S)
  let g := Spec.map φ
  have : Flat g := Flat.SpecMap_iff.mpr flat
  let G := (Scheme.Modules.pullback p).obj F
  let eR := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv
  let _ := baseAlgebra g
  let _ := baseModule f F ⊤
  let _ := baseModule f' G ⊤
  let _ := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let _ := Module.compHom Γ(G, ⊤) ((Scheme.ΓSpecIso (.of S)).inv ≫ f'.appTop).hom
  have hmap (x : R) : eS (algebraMap R S x) = g.appTop.hom (eR x) :=
    congrArg (fun m : CommRingCat.of R ⟶ Γ(Spec (.of S), ⊤) ↦ m.hom x) (Scheme.ΓSpecIso_inv_naturality φ)
  have : RingHomInvPair eR.toRingHom eR.symm.toRingHom := RingHomInvPair.of_ringEquiv eR
  have : RingHomInvPair eR.symm.toRingHom eR.toRingHom := RingHomInvPair.of_ringEquiv_symm eR
  let a : S ≃ₛₗ[eR.toRingHom] Γ(Spec (.of S), ⊤) :=
    { eS.toAddEquiv with
      map_smul' := fun r s ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        change eS (algebraMap R S r * s) = (g.appLE ⊤ ⊤ _).hom (eR r) * eS s
        rw [map_mul, hmap, ht] }
  let b : Γ(F, ⊤) ≃ₛₗ[eR.toRingHom] Γ(F, ⊤) :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ by
        change f.appTop.hom (eR r) • x = (f.appLE ⊤ ⊤ _).hom (eR r) • x
        rw [ht] }
  let d := TensorProduct.congr a b
  obtain ⟨u, _⟩ := exists_linearEquiv_sections_baseChange square F
  let v := d.toAddEquiv.trans u.toAddEquiv
  refine ⟨{ v with map_smul' := fun s x ↦ ?_ }⟩
  have compat : ∀ x : S ⊗[R] Γ(F, ⊤), d (s • x) = eS s • d x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t y =>
      change a (s * t) ⊗ₜ _ = (eS s * a t) ⊗ₜ _
      rw [show a (s * t) = eS s * a t from eS.map_mul _ _]
    | add x y hx hy => rw [smul_add, d.map_add, d.map_add, smul_add, hx, hy]
  change u (d (s • x)) = f'.appTop.hom (eS s) • u (d x)
  rw [compat, map_smul]
  let z : Γ(G, ⊤) := u (d x)
  exact congrArg (fun m : Γ(Spec (.of S), ⊤) ⟶ Γ(Y, ⊤) ↦ m.hom (eS s) • z) (ht f')

/-- At the generic point the fibre rank of every power of the polarization
is the dimension of its global sections on the generic fibre. -/
theorem sectionFibreRank_generic {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X Y : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsProper f] (p : Y ⟶ X)
    (h : Y ⟶ Spec (.of (⊥ : Ideal R).ResidueField))
    (sq : IsPullback p h f (Spec.map (CommRingCat.ofHom (algebraMap R (⊥ : Ideal R).ResidueField))))
    (L : X.Modules) [IsInvertibleModule X L] (j : ℕ) :
    let K := (⊥ : Ideal R).ResidueField
    let D := (Scheme.Modules.pullback p).obj (tensorPowModule X L (j : ℤ))
    letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of K)).inv ≫ h.appTop).hom
    sectionFibreRank f L j ⊥ = Module.finrank K Γ(D, ⊤) := by
  let K := (⊥ : Ideal R).ResidueField
  let B := tensorPowModule X L (j : ℤ)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property B :=
    isInvertibleModule_tensorPowModule X L _
  have : B.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X B
  have : B.IsQuasicoherent := isQuasicoherent_of_isCoherent B
  have flat : RingHom.Flat (algebraMap R K) := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))
  let _ := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let _ := Module.compHom Γ((Scheme.Modules.pullback p).obj B, ⊤) ((Scheme.ΓSpecIso (.of K)).inv ≫ h.appTop).hom
  obtain ⟨e⟩ := flatBaseChange_sections flat p h f sq B
  rw [sectionFibreRank_eq_power]
  exact e.finrank_eq

end DimensionGrowth.Katz
