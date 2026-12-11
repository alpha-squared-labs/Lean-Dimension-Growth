/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseFiniteLevels

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TorsionFreeModel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FiniteLevelStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SitePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.PointFiber
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantSerreClass
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteRingModuleUnderlyingAbelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerre.FiniteLocallyConstantAbelian

/-!
# The levels of a lisse ℓ-adic sheaf are finite locally constant

An ℓ-adic sheaf `F = {Fₙ}` is lisse when every `Fₙ` is locally constant
([Tag 03UM](https://stacks.math.columbia.edu/tag/03UM)). Since the stalks of `Fₙ` are finite
(Tag 03UQ), the local values are finite, so every `Fₙ` is a *finite* locally constant sheaf of
`ℤ/ℓⁿ⁺¹ℤ`-modules: over a member `V` of a trivialising covering which has a point, a geometric
point of `X` lifts to `V` and the stalk there is the local value; the members without points are
superfluous, being covered by the empty sieve.

The levels of the torsion-free model `ℓᴺ F` of a lisse `F` are again finite locally constant: the
underlying abelian sheaf of each is the image of an endomorphism of a finite locally constant
abelian sheaf, and these form a weak Serre subcategory (Tag 093U (2)).

## Main results

* `LAdicSheaf.isFiniteLocallyConstant_level_of_isLisse`: the levels of a lisse ℓ-adic sheaf are
  finite locally constant.
* `LAdicSheaf.isFiniteLocallyConstant_underlyingLAdicLevel_of_isLisse`: so are their underlying
  abelian sheaves.
* `LAdicSheaf.isFiniteLocallyConstant_underlyingLAdicLevel_torsionFreeModel`: so are those of the
  torsion-free model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.ConstantSheaf

universe u

namespace Stacks.EtaleCohomology

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ}

variable [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
  ((smallEtaleBaseChange B f).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.obj S.property)
    (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
  HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.obj X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

variable [Fact ℓ.Prime] [IsNoetherian X.obj]

namespace LAdicSheaf

/-- The underlying abelian sheaves of the levels of a lisse ℓ-adic sheaf are finite locally
constant. -/
public theorem isFiniteLocallyConstant_underlyingLAdicLevel_of_isLisse
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) (n : ℕ) :
    IsFiniteLocallyConstant (SmallEtale.topology B X.obj X.property)
      (underlyingLAdicLevel B X ℓ F n) :=
  (isFiniteLocallyConstant_moduleSheaf_iff_forget₂ _ _ _).1
    (isFiniteLocallyConstant_level_of_isLisse F hF n)

/-- **The levels of the torsion-free model of a lisse ℓ-adic sheaf are finite locally
constant**, on underlying abelian sheaves: `ℓᴺ F_{N+n}` is the image of the endomorphism `ℓᴺ` of
the finite locally constant sheaf `F_{N+n}`, the kernel of the projection onto its cokernel. -/
public theorem isFiniteLocallyConstant_underlyingLAdicLevel_torsionFreeModel
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) (N n : ℕ) :
    IsFiniteLocallyConstant (SmallEtale.topology B X.obj X.property)
      (underlyingLAdicLevel B X ℓ (torsionFreeModel F N) n) := by
  let P := isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
    (SmallEtale.topology B X.obj X.property)
  have : P.IsWeakSerreClass :=
    SmallEtale.isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf B X.obj X.property
  have h : P (underlyingLAdicLevel B X ℓ F (N + n)) :=
    isFiniteLocallyConstant_underlyingLAdicLevel_of_isLisse F hF (N + n)
  have hc : P (cokernel ((ℓ ^ N) • 𝟙 (underlyingLAdicLevel B X ℓ F (N + n)))) :=
    P.prop_cokernel _ h h
  exact P.prop_of_iso (torsionFreeModelLevelIso F N n).symm (P.prop_kernel _ h hc)

end LAdicSheaf

end Stacks.EtaleCohomology

end
