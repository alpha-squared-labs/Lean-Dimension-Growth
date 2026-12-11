/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierIrreducibleProperCurve
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericBinaryLine

/-! The ordinary top group in a compactified relative curve. The second
direct image is oriented by its geometric rank on a normal integral open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local notation "F₂" => ZMod 2
local notation "B" => ModuleCat.{0} F₂
local notation "N" => ModuleCat.of F₂ F₂
local notation:max "L" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) B).obj (N)
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- One-dimensional geometric stalks on a normal integral open of the base
suffice for the top Leray comparison. Bad fibres outside that open may contribute
to the second image. -/
theorem fourierProperCurveTopOfGeometricRank {A S X : Scheme.{0}} [IrreducibleSpace S]
    [IsIntegral A] [IsNormal A] (a : A ⟶ S) [IsOpenImmersion a]
    (p : S ⟶ Spec (.of K)) [IsProper p] (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ))
    (f : X ⟶ S) [IsProper f] (U V : X.Opens) [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)]
    (cover : U ⊔ V = ⊤) (fibres : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback f s : Scheme.{0}) ≤ 1) (F : Sheaf X.smallEtaleTopology B)
    (rank : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ A),
      Nonempty ((Scheme.pointSmallEtale (s ≫ a)).sheafFiber.obj (((push f F₂).rightDerived 2).obj F) ≅ N)) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) (2*(e+2)) ≃+ fourierOrdinaryConstantBinary S (2*(e+1))) := by
  let D := ((push f F₂).rightDerived 2).obj F
  obtain ⟨O,nonempty,⟨orient⟩⟩ := fourierGenericBinaryLineOfStalks ((arithmeticPullback a B).obj D)
    (fun s ↦ ⟨(arithmeticPullbackStalk a B s).app D ≪≫ (rank s).some⟩)
  have : Nonempty O.toScheme := Set.nonempty_coe_sort.mpr nonempty
  exact fourierProperCurveTopOfGenericSecond (O.ι ≫ a) p e dim f U V cover fibres F
    ((arithmeticPullbackComp B O.ι a).app D ≪≫ orient)

/-- The binary compact top group descends one dimension for a smooth family
of geometrically irreducible curves on a normal proper base, given a
compactification with two relative affine charts and fibres of dimension at most one. -/
theorem fourierSmoothFamilyCompactTop {W S : Scheme.{0}} [IsIntegral S] [IsNormal S]
    (p : S ⟶ Spec (.of K)) [IsProper p] (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ))
    (r : W ⟶ S) [SmoothOfRelativeDimension 1 r] [GeometricallyIrreducible r] (T : TauCeti.Compactification r)
    (U V : T.Xbar.Opens) [IsAffineHom (U.ι ≫ T.p)] [IsAffineHom (V.ι ≫ T.p)] (cover : U ⊔ V = ⊤)
    (fibres : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback T.p s : Scheme.{0}) ≤ 1) :
    Nonempty (fourierStacksConstantCompactExt T.j F₂ (2*(e+2)) ≃+ fourierOrdinaryConstantBinary S (2*(e+1))) := by
  let F := (extensionByZero T.j F₂).obj (L W)
  have top := fourierProperCurveTopOfGeometricRank (𝟙 S) p e dim T.p U V cover fibres F
    (fun s ↦ ⟨fourierSmoothCurveSecondStalk (s ≫ 𝟙 S) r T p U V cover⟩)
  exact top.map fun edge ↦ (fourierStacksConstantCompactExtEquiv T.j F₂ _).symm.trans
    ((fourierStacksConstantCompactEquiv T.j F₂ _).symm.trans edge)

/-- On any normal integral nonempty open of the base it suffices that the
algebraically closed fibres be irreducible curves, possibly singular or nonreduced.
The conclusion computes the ordinary top group of the total space. -/
theorem fourierOrdinaryTopOfIrreducibleCurveFibres {A S X : Scheme.{0}} [IrreducibleSpace S]
    [IsIntegral A] [IsNormal A] (a : A ⟶ S) [IsOpenImmersion a]
    (p : S ⟶ Spec (.of K)) [IsProper p] (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ))
    (f : X ⟶ S) [IsProper f] (U V : X.Opens) [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)]
    (cover : U ⊔ V = ⊤) (fibres : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback f s : Scheme.{0}) ≤ 1)
    (good : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ A),
      IrreducibleSpace (pullback f (s ≫ a) : Scheme.{0}) ∧ topologicalKrullDim (pullback f (s ≫ a) : Scheme.{0}) = 1) :
    Nonempty (fourierOrdinaryConstantBinary X (2*(e+2)) ≃+ fourierOrdinaryConstantBinary S (2*(e+1))) := by
  apply fourierProperCurveTopOfGeometricRank a p e dim f U V cover fibres (L X)
  intro Ω _ _ s
  obtain ⟨v,fac⟩ := fourierGermAlgebraicPoint_factors a s
  obtain ⟨irr,one⟩ := good v
  rw [fac] at irr one
  exact fourierIrreducibleCurveSecondStalk p f U V cover (s ≫ a) one

end DimensionGrowth
