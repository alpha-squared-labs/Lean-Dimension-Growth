/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricFieldTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateBaseChange

/-! Naturality of geometric base change for the arithmetic Fourier integral. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- Paste the naturality squares of two consecutive functors. -/
def pasteFourierFunctorSquares {A B C A' B' C' : Type*}
    [Category* A] [Category* B] [Category* C] [Category* A'] [Category* B'] [Category* C']
    {F : A ⥤ B} {G : B ⥤ C} {F' : A' ⥤ B'} {G' : B' ⥤ C'}
    {a : A ⥤ A'} {b : B ⥤ B'} {c : C ⥤ C'}
    (e : F ⋙ b ≅ a ⋙ F') (d : G ⋙ c ≅ b ⋙ G') :
    (F ⋙ G) ⋙ c ≅ a ⋙ F' ⋙ G' :=
  Functor.isoWhiskerLeft F d ≪≫ Functor.isoWhiskerRight e G'

variable (Λ : Type) [CommRing Λ]
local notation "D" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f

/-- Compare the two composites of derived inverse images in a commutative square. -/
def fourierInverseImageSquare {S X Y Z : Scheme.{0}} (a : S ⟶ X) (b : X ⟶ Z)
    (c : S ⟶ Y) (d : Y ⟶ Z) (h : a ≫ b = c ≫ d) :
    (D b) ⋙ (D a) ≅ (D d) ⋙ (D c) :=
  (etaleModuleDerivedInverseImagePlusCompIsoAny Λ a b).symm ≪≫
    eqToIso (congrArg (fun f => D f) h) ≪≫ etaleModuleDerivedInverseImagePlusCompIsoAny Λ c d

variable (k : Type) [Field k] [Fintype k] (m : ℕ) [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "L" => fourierVectorKernel k m Λ ψ B o

/-- The normalized arithmetic Fourier integral commutes naturally with arbitrary base change. -/
def normalizedVectorFourier_geometricBaseChangeIso (j : CompactificationOf (Over.mk (π)))
    {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) :
    normalizedVectorTransform k m Λ ψ B o j ⋙ (D (pullback.fst (π) g)) ≅
      (D (pullback.fst (π) g)) ⋙ geometricVectorFourierTransform k m Λ ψ B o j g := by
  let sq := fourierProductBaseChange_isPullback (π) g
  let r := pullback.snd (π) g
  let t := fourierProductBaseChangeMap (π) g
  let s := fourierInverseImageSquare Λ t (pullback.fst (π) (π)) (pullback.fst r r)
    (pullback.fst (π) g) (pullback.lift_fst ..)
  let twist := etaleModuleDerivedInverseImageTensorRightIso Λ t (L) (fourierVectorKernel_exact k m Λ ψ B o)
    (fourierGeometricKernel_exact k m Λ ψ B o g)
  let shriek := isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq (j.baseChange (IsPullback.of_hasPullback (π) (π))))
  let result := pasteFourierFunctorSquares (pasteFourierFunctorSquares (pasteFourierFunctorSquares s twist) shriek)
    ((D (pullback.fst (π) g)).commShiftIso (m : ℤ))
  exact result

/-- The natural comparison on the standard affine coordinates over an arbitrary extension field. -/
def normalizedVectorFourier_fieldBaseChangeIso (Ω : Type) [Field Ω] [Algebra k Ω]
    (j : CompactificationOf (Over.mk (π))) :
    normalizedVectorTransform k m Λ ψ B o j ⋙ (D (fourierFieldBaseMap k Ω m)) ≅
      (D (fourierFieldBaseMap k Ω m)) ⋙ fieldVectorFourierTransform k Ω m Λ ψ B o j := by
  let g := Spec.algebraMap k Ω
  let r := pullback.fst (π) g
  let v := fourierFieldBaseMap k Ω m
  let sq := fourierFieldBaseMap_isPullback k Ω m
  let e := sq.isoPullback
  let T := geometricVectorFourierTransform k m Λ ψ B o j g
  let a : (D v) ≅ (D r) ⋙ (D e.hom) := eqToIso (congrArg (fun f => D f) sq.isoPullback_hom_fst.symm) ≪≫
    etaleModuleDerivedInverseImagePlusCompIsoAny Λ e.hom r
  let b : (D r) ≅ (D v) ⋙ (D e.inv) := eqToIso (congrArg (fun f => D f) sq.isoPullback_inv_fst.symm) ≪≫
    etaleModuleDerivedInverseImagePlusCompIsoAny Λ e.inv v
  exact Functor.isoWhiskerLeft (normalizedVectorTransform k m Λ ψ B o j) a ≪≫ Functor.isoWhiskerRight (normalizedVectorFourier_geometricBaseChangeIso Λ k m ψ B o j g) (D e.hom) ≪≫
    Functor.isoWhiskerRight b (T ⋙ (D e.hom))

end DimensionGrowth.Fourier
