/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualTower

/-! Geometric stalks of the pullback of the arithmetic compact coefficient
sheaf. At an interior point they are the twisted dual stalks at the projected
point, with the same separably closed field. All boundary stalks vanish. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

universe u
variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {R : Type u} [Ring R]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A lift to an étale neighbourhood contained in the open has the same
underlying morphism whether the triangle is taken over the open or over X. -/
def openPointFibreEquiv (s : Spec (.of Ω) ⟶ U) (W : U.Etale) :
    (Scheme.pointSmallEtale (s ≫ j)).fiber.obj ((openSite j).obj W) ≃
      (Scheme.pointSmallEtale s).fiber.obj W where
  toFun t := Over.homMk t.left ((cancel_mono j).mp ((Category.assoc _ _ _).trans (Over.w t)))
  invFun t := Over.homMk t.left ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (Over.w t)))
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Over.OverMorphism.ext rfl

/-- The geometric stalk of the sheafified left Kan extension on its open,
naturally in the original module sheaf. -/
def extensionByZero_interiorStalk (s : Spec (.of Ω) ⟶ U) :
    extensionByZero j R ⋙ (Scheme.pointSmallEtale (s ≫ j)).sheafFiber ≅
      (Scheme.pointSmallEtale s).sheafFiber := by
  let e : openSite j ⋙ (Scheme.pointSmallEtale (s ≫ j)).fiber ≅ (Scheme.pointSmallEtale s).fiber :=
    NatIso.ofComponents (fun W ↦ (openPointFibreEquiv j s W).toIso) fun _ ↦ rfl
  let Φ := Scheme.pointSmallEtale (s ≫ j)
  let Ψ := Scheme.pointSmallEtale s
  exact ((conjugateIsoEquiv ((extensionByZeroAdjunction (R := R) j).comp Φ.skyscraperSheafAdjunction)
    Ψ.skyscraperSheafAdjunction).symm
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso (openSite j) e (ModuleCat.{u} R))).symm

/-- A boundary stalk vanishes for every choice of geometric point above its
underlying point, including after composition with a field projection. -/
theorem extensionByZero_geometricBoundary (F : Sheaf U.smallEtaleTopology (ModuleCat.{u} R))
    (s : Spec (.of Ω) ⟶ X) (outside : s default ∉ Set.range j) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((extensionByZero j R).obj F)) := by
  let adj := (extensionByZeroAdjunction (R := R) j).comp (Scheme.pointSmallEtale s).skyscraperSheafAdjunction
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv F _).injective
  ext W : 3
  apply Pi.hom_ext
  intro t
  let v := Scheme.pointSmallEtaleFiberObjToPreimage s rfl (X := (openSite j).obj W.unop) t
  exact (outside ⟨W.unop.hom v.1,v.2⟩).elim

/-- A geometric point whose image lies in the open factors through the open
with its original residue-field morphism. -/
def liftPointToOpen (s : Spec (.of Ω) ⟶ X) (inside : s default ∈ Set.range j) :
    Spec (.of Ω) ⟶ U :=
  IsOpenImmersion.lift j s (by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x default])

omit [IsSepClosed Ω] in
theorem liftPointToOpen_fac (s : Spec (.of Ω) ⟶ X) (inside : s default ∈ Set.range j) :
    liftPointToOpen j s inside ≫ j = s := IsOpenImmersion.lift_fac ..

/-- Transport of the module stalk along equality of geometric points. -/
def pointStalkOfEq {s t : Spec (.of Ω) ⟶ X} (eq : s = t)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (Scheme.pointSmallEtale s).sheafFiber.obj F ≅ (Scheme.pointSmallEtale t).sheafFiber.obj F := by
  cases eq
  exact Iso.refl _

section Arithmetic
variable {A B : Scheme.{0}} (f : A ⟶ B) {T : Type} [CommRing T]
  {E : Type} [Field E] [IsSepClosed E]
  (s : Spec (.of E) ⟶ A) (F : Sheaf B.smallEtaleTopology (ModuleCat.{0} T))

/-- The abelian pullback used to define the cohomology action and the
module-valued pullback have the same underlying geometric stalks. -/
def arithmeticPullbackUnderlyingStalk :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((arithmeticPullback f AddCommGrpCat.{0}).obj (underlyingAbelian F)) ≅
      (forget₂ (ModuleCat.{0} T) AddCommGrpCat.{0}).obj
        ((Scheme.pointSmallEtale s).sheafFiber.obj ((arithmeticPullback f (ModuleCat.{0} T)).obj F)) :=
  (arithmeticPullbackStalk f AddCommGrpCat.{0} s).app (underlyingAbelian F) ≪≫
    ((Scheme.pointSmallEtale (s ≫ f)).sheafFiberCompIso (forget₂ (ModuleCat.{0} T) AddCommGrpCat.{0})).app F ≪≫
    (forget₂ (ModuleCat.{0} T) AddCommGrpCat.{0}).mapIso
      ((arithmeticPullbackStalk f (ModuleCat.{0} T) s).app F).symm

end Arithmetic
end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist.FiniteCoefficients
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "D" => fixedSquareDiscriminant m d e
local notation "Dg" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "C" => parameterCompactification k D
local notation "Cg" => parameterCompactification κ Dg
local notation "π" => pencilLineProjection k
local notation "πU" => pencilOpenProjection m d e
set_option quotPrecheck false in
local notation "L" n:arg => ModuleCat.{0} (Level k n)
local notation "E" n:arg => torsionTwistedDual m d e n k
set_option quotPrecheck false in
local notation "G" n:arg => (extensionByZero (C).j (Level k n)).obj (E n)

/-- The finite coefficient sheaf on the geometric projective line obtained by
first extending by zero over the arithmetic field, then pulling back. -/
abbrev pulledCompactCoefficient (n : ℕ) := (arithmeticPullback π (L n)).obj (G n)

/-- Projection carries a geometric interior stalk onto the original arithmetic
twisted dual stalk at exactly the composite point. -/
def pulledCompactCoefficient_interior (n : ℕ) (s : Spec (.of Ω) ⟶ parameterOpen Dg) :
    (Scheme.pointSmallEtale (s ≫ (Cg).j)).sheafFiber.obj (pulledCompactCoefficient m d e n) ≅
      (Scheme.pointSmallEtale (s ≫ πU)).sheafFiber.obj (E n) := by
  have w : (s ≫ (Cg).j) ≫ π = (s ≫ πU) ≫ (C).j :=
    (Category.assoc s (Cg).j π).trans ((congrArg (fun g : parameterOpen Dg ⟶ (C).Xbar ↦ s ≫ g)
      (pencilProjection_chart m d e).symm).trans (Category.assoc s πU (C).j).symm)
  exact (arithmeticPullbackStalk π (L n) (s ≫ (Cg).j)).app (G n) ≪≫
    pointStalkOfEq w (G n) ≪≫ (extensionByZero_interiorStalk (C).j (s ≫ πU)).app (E n)

theorem pulledCompactCoefficient_boundary (n : ℕ) (s : Spec (.of Ω) ⟶ (Cg).Xbar)
    (outside : s default ∉ Set.range (Cg).j) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (pulledCompactCoefficient m d e n)) := by
  have h : (s ≫ π) default ∉ Set.range (C).j := fun mem ↦ outside
    ((projectiveFieldMap_open_mem inc (geometricDiscriminant m d e) _).mp mem)
  exact (extensionByZero_geometricBoundary (C).j (E n) (s ≫ π) h).of_iso
    ((arithmeticPullbackStalk π (L n) s).app (G n))

/-- The interior assertion for an arbitrary ambient geometric point with
image in the open. -/
def pulledCompactCoefficient_interiorOfMem (n : ℕ) (s : Spec (.of Ω) ⟶ (Cg).Xbar)
    (inside : s default ∈ Set.range (Cg).j) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (pulledCompactCoefficient m d e n) ≅
      (Scheme.pointSmallEtale (liftPointToOpen (Cg).j s inside ≫ πU)).sheafFiber.obj (E n) := by
  have e := pulledCompactCoefficient_interior m d e n (liftPointToOpen (Cg).j s inside)
  rw [liftPointToOpen_fac] at e
  exact e

/-- The underlying abelian cohomology functor uses this precise coefficient
sheaf before taking étale cohomology. -/
abbrev pulledCompactAbelian (n : ℕ) :=
  (arithmeticPullback π AddCommGrpCat.{0}).obj (underlyingAbelian (G n))

def pulledCompactAbelian_interior (n : ℕ) (s : Spec (.of Ω) ⟶ parameterOpen Dg) :
    (Scheme.pointSmallEtale (s ≫ (Cg).j)).sheafFiber.obj (pulledCompactAbelian m d e n) ≅
      (forget₂ (L n) AddCommGrpCat.{0}).obj ((Scheme.pointSmallEtale (s ≫ πU)).sheafFiber.obj (E n)) :=
  arithmeticPullbackUnderlyingStalk π (s ≫ (Cg).j) (G n) ≪≫
    (forget₂ (L n) AddCommGrpCat.{0}).mapIso (pulledCompactCoefficient_interior m d e n s)

theorem pulledCompactAbelian_boundary (n : ℕ) (s : Spec (.of Ω) ⟶ (Cg).Xbar)
    (outside : s default ∉ Set.range (Cg).j) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (pulledCompactAbelian m d e n)) :=
  ((forget₂ (L n) AddCommGrpCat.{0}).map_isZero (pulledCompactCoefficient_boundary m d e n s outside)).of_iso
    (arithmeticPullbackUnderlyingStalk π s (G n))

end DimensionGrowth.FixedSquareEllipticOpen
