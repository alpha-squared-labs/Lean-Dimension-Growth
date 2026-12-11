/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteFieldFrobeniusElement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.MatrixCoinvariantFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf

/-! The curve coinvariants input of the Weil II argument, with its original Frobenius convention. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

/-- **`H²_c` of `ℱ_τ` on a smooth geometrically connected curve is the geometric coinvariants,
twisted by `(-1)`** (Tag 03VN): for every lift `φ` of the inverse of the Frobenius of `k`, there is
an isomorphism with the coinvariants of `τ` under `π₁(U_k̄)` carrying `π_U^*` to `q · φ`. -/
public def CurveCoinvariantsInput : Prop :=
  ∀ (B : BigEtaleSite.{u}) (U : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
    (k : Type u) [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n) (_ : ℓ ≠ p)
    (x : GeometricPoint U.obj)
    {m : ℕ} (τ : EtaleFundamentalGroup U.obj x →* GL (Fin m) ℚ_[ℓ]) (hτ : Continuous τ)
    (φ : EtaleFundamentalGroup U.obj x),
    etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p n hcard (x.map f))⁻¹ →
    ∃ e : (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
          (LAdicSheaf.representationSheaf B U x τ hτ) 2) ≃ₗ[ℚ_[ℓ]]
        Representation.Coinvariants ((matrixRepresentation τ).comp
          (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype),
      ∀ v, e ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar p n hcard
          (LAdicSheaf.representationSheaf B U x τ hτ) 2).hom v) =
        ((p ^ n : ℕ) : ℚ_[ℓ]) • coinvariantsFrobenius (etaleFundamentalGroupMap f x).toMonoidHom.ker
          τ φ (e v)

end Stacks.EtaleCohomology

end
