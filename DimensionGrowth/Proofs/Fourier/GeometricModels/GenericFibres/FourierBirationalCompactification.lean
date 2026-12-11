/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierBirationalCubeSource
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability

/-! A common graph reduces comparison of top compact cohomology to a purely
geometric modification admitting finite projective coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K : Type} [Field K]

/-- Two integral proper varieties sharing a dense open have an integral
proper common modification over the ground field. -/
theorem fourierSharedOpen_commonModification {U X Z : Scheme.{0}} [IsIntegral U] [IsIntegral X] [IsIntegral Z]
    (p : X ⟶ Spec (.of K)) [IsProper p] (q : Z ⟶ Spec (.of K)) [IsProper q]
    (u : U ⟶ X) [IsOpenImmersion u] (i : U ⟶ Z) [IsOpenImmersion i] (du : DenseRange u) (di : DenseRange i)
    (eq : u ≫ p = i ≫ q) : ∃ (B : Scheme.{0}) (_ : IsIntegral B) (f : B ⟶ X) (_ : IsProper f)
      (g : B ⟶ Z) (_ : IsProper g), IsBirational f ∧ IsBirational g ∧ f ≫ p = g ≫ q := by
  let j := pullback.lift u i eq
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace U := u.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  have : IsIntegral j.image := inferInstance
  let f := j.imageι ≫ pullback.fst p q
  let g := j.imageι ≫ pullback.snd p q
  have e₁ : j.toImage ≫ f = u := by rw [show j.toImage ≫ f = j ≫ pullback.fst p q from j.toImage_imageι_assoc _,pullback.lift_fst]
  have e₂ : j.toImage ≫ g = i := by rw [show j.toImage ≫ g = j ≫ pullback.snd p q from j.toImage_imageι_assoc _,pullback.lift_snd]
  have : IsDominant u := ⟨du⟩
  have : IsDominant i := ⟨di⟩
  have b₁ : IsBirational (j.toImage ≫ f) := e₁.symm ▸ fourierBirationalAtGeneric u inferInstance
  have b₂ : IsBirational (j.toImage ≫ g) := e₂.symm ▸ fourierBirationalAtGeneric i inferInstance
  have := b₁.isDominant
  have := b₂.isDominant
  have := IsDominant.of_comp j.toImage f
  have := IsDominant.of_comp j.toImage g
  exact ⟨j.image,‹_›,f,by dsimp [f]; infer_instance,g,by dsimp [g]; infer_instance,
    (fourierBirational_factors j.toImage f b₁).2,(fourierBirational_factors j.toImage g b₂).2,
    by simp only [f,g,Category.assoc,pullback.condition]⟩

/-- A proper birational modification finite over a product of coordinate lines,
over the same field. The number of coordinates may exceed the dimension. -/
@[expose] def FourierCubeModification (K : Type) [Field K] : Prop :=
  ∀ (S : Scheme.{0}) [IsIntegral S] (p : S ⟶ Spec (.of K)) [IsProper p],
    ∃ (B : Scheme.{0}) (_ : IsIntegral B) (f : B ⟶ S) (_ : IsProper f) (_ : IsBirational f)
      (n : ℕ) (a : B ⟶ (fourierGluedCube K n).Xbar), IsFinite a ∧ a ≫ (fourierGluedCube K n).p = f ≫ p

/-- A geometric cubical modification of the common graph transfers the known
binary top class of a finite model to any given integral proper variety. -/
theorem fourierProper_top_of_cubeModification [IsAlgClosed K] [NeZero (2 : K)]
    (modif : FourierCubeModification K) {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (.of K))
    [IsProper p] (e : ℕ) (dim : topologicalKrullDim X = (e+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+ ZMod 2) := by
  obtain ⟨W,Z,_,_,_,u,_,i,_,a,_,du,di,dz,eq⟩ := fourierProper_finiteCubeSharedOpen p (e+1) dim
  let q := a ≫ (fourierGluedCube K (e+1)).p
  obtain ⟨S,_,l,_,r,_,bl,br,fac⟩ := fourierSharedOpen_commonModification p q u i du di eq.symm
  obtain ⟨B,_,f,_,bf,n,h,_,overB⟩ := modif S (l ≫ p)
  obtain ⟨α⟩ := fourierBirational_top_of_finiteCubeSource p (f ≫ l) (bf.comp bl) n h
    (overB.trans (Category.assoc _ _ _).symm) e dim.le
  obtain ⟨β⟩ := fourierBirational_top_of_finiteCubeSource q (f ≫ r) (bf.comp br) n h
    (by rw [Category.assoc,← fac]; exact overB) e dz.le
  obtain ⟨top⟩ := fourierFiniteCube_top e K Z a dz
  exact ⟨α.trans (β.symm.trans top)⟩

/-- For the geometric input of `Claim.fourierSupport` it suffices to construct the indicated
proper birational modifications. The Fourier input remains on the same realization. -/
theorem geometricRanks_fourierSupport_of_cubeModification (E : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (modif : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → FourierCubeModification (Alg k)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_compactTop E ι fourier
  intro k _ _ odd e
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  apply (fourierFiniteEtaleBinary_iff_properOrdinary (K := Alg k) (e+1)).mpr
  intro X _ p _ dim
  obtain ⟨top⟩ := fourierProper_top_of_cubeModification (modif k odd) p (e+1) dim
  exact ⟨Finite.of_injective top top.injective,(Nat.card_congr top.toEquiv).trans_le (by simp)⟩

end DimensionGrowth
