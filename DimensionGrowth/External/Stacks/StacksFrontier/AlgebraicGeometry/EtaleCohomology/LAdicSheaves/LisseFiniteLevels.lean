/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FiniteLevelStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SitePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.PointFiber
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantSerreClass

/-! Finite locally constant levels of lisse ℓ-adic sheaves (Tags 03UM and 03UQ). -/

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

/-- **The levels of a lisse ℓ-adic sheaf are finite locally constant**: the local values of a
locally constant level are its stalks at geometric points lifting to the trivialising members,
which are finite (Tag 03UQ); members without points are dropped, being covered by the empty
sieve. -/
public theorem isFiniteLocallyConstant_level_of_isLisse (F : LAdicSheaf.{u, u + 1} B X ℓ)
    (hF : F.IsLisse) (n : ℕ) :
    IsFiniteLocallyConstant (SmallEtale.topology B X.obj X.property) (F.level n) := by
  have : ∀ Y : SmallEtale B X.obj X.property,
      ((SmallEtale.topology B X.obj X.property).over Y).WEqualsLocallyBijective
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) := fun Y =>
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{u, u + 1, 0, 0} _ _
  have : PreservesFilteredColimitsOfSize.{u + 1, u + 1}
      (forget (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))) := by
    rw [← HasForget₂.forget_comp (C := ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (D := AddCommGrpCat.{u + 1})]
    infer_instance
  refine ⟨fun U => ?_⟩
  obtain ⟨I, V, f, hcov, hconst⟩ := (hF n).exists_cover U
  let I' := {i : I // Nonempty ((SmallEtale.toScheme B X.obj X.property).obj (V i))}
  refine ⟨I', fun i => V i.val, fun i => f i.val, ?_, fun i => ?_⟩
  · refine (SmallEtale.topology B X.obj X.property).transitive hcov _ fun W g hg => ?_
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff V f g).mp hg
    by_cases hi : Nonempty ((SmallEtale.toScheme B X.obj X.property).obj (V i))
    · have hmem : (Sieve.ofArrows (fun j : I' => V j.val) (fun j => f j.val)).arrows (a ≫ f i) :=
        (Sieve.mem_ofArrows_iff (fun j : I' => V j.val) (fun j => f j.val) (a ≫ f i)).2
          ⟨⟨i, hi⟩, a, rfl⟩
      rw [Sieve.pullback_eq_top_of_mem _ hmem]
      exact (SmallEtale.topology B X.obj X.property).top_mem W
    · have hW : IsEmpty ((SmallEtale.toScheme B X.obj X.property).obj W) :=
        ⟨fun w => hi ⟨((SmallEtale.toScheme B X.obj X.property).map a).base w⟩⟩
      exact (SmallEtale.topology B X.obj X.property).superset_covering bot_le
        (bot_mem_topology B X.property hW)
  · obtain ⟨E, ⟨e⟩⟩ := (hconst i.val).mem_essImage
    obtain ⟨v⟩ := i.property
    let t : GeometricPoint X.obj :=
      (GeometricPoint.ofPoint ((SmallEtale.toScheme B X.obj X.property).obj (V i.val)) v).map
        (B.inclusion.map (V i.val).obj.hom)
    let y : (geometricPointFiber B X.obj X.property t).obj (V i.val) :=
      ⟨(GeometricPoint.ofPoint _ v).hom, rfl⟩
    exact ⟨E, @Finite.of_equiv _ _ (finite_finiteLevelStalk B X ℓ F t n)
      (sheafFiberIsoOfConstantOver (geometricPointSitePoint B X.obj X.property t) y
        (F.level n) E e).toLinearEquiv.toEquiv, ⟨e⟩⟩

end LAdicSheaf

end Stacks.EtaleCohomology

end
