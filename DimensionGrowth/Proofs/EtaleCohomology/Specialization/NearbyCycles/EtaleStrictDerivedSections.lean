/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionContinuity
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictCechModel
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAcyclicResolutionComparison

/-! Strict-local sections, their derived functors on the source site, and the affine Čech criterion for Stacks 03Q9. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- The local inverse image of a chart section commutes with coefficient maps. -/
theorem chartSection_coeff {X Y : Scheme.{0}} (s : Y ⟶ X) {F G : Sheaf X.smallEtaleTopology M}
    (h : F ⟶ G) {U : X.Etale} {V : Y.Etale} (k : V ⟶ (etaleBaseChange s).obj U) :
    h.hom.app (op U) ≫ chartSection s G k = chartSection s F k ≫ ((arithmeticPullback s M).map h).hom.app (op V) := by
  let A := (etaleBaseChange s).sheafAdjunctionContinuous M X.smallEtaleTopology Y.smallEtaleTopology
  let b := (arithmeticPullback s M).map h
  have e := congrArg (fun f ↦ ((sheafToPresheaf X.smallEtaleTopology M).map f).app (op U)) (A.unit.naturality h)
  change h.hom.app _ ≫ (A.unit.app G).hom.app _ = (A.unit.app F).hom.app _ ≫ b.hom.app _ at e
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (b.hom.naturality k.op).symm).trans (Category.assoc _ _ _).symm)))

variable {A T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ A)
    (f : T ⟶ A)
local notation "N" => chartEtaleDiagram t ⋙ etaleBaseChange f
local notation "c₀" => (Over.pullback f).mapCone (EtaleBaseChange.chartOverCone t)
local notation "s₀" => (c₀).pt.hom
local notation "V" => baseObject (c₀).pt.left
local notation "Φ" => Scheme.pointSmallEtale t
local notation "H" => kanStages (N) (c₀) (s₀) (V) (etaleLimitTerminalPresentation (N) (c₀))

theorem strictDirectImageSectionMap_stage (F : Sheaf T.smallEtaleTopology M) (i : smallPointedChart t) :
    let v := (chartInclusion t).obj i
    (Φ).toPresheafFiber v.obj v.val ((push f R).obj F).obj ≫ strictDirectImageSectionMap t f F =
      chartSection (s₀) F (etaleStageLeg (N) (c₀) i) := by
  let D := (Functor.Elements.π (Φ).fiber).op ⋙ ((push f R).obj F).obj
  let E := chartInclusion t
  let v := E.obj i
  change colimit.ι D (E.op.obj (op i)) ≫ (Functor.Final.colimitIso E.op D).inv ≫ chartSectionComparison (s₀) F (H) = _
  rw [Functor.Final.ι_colimitIso_inv_assoc]
  exact colimit.ι_desc (chartSectionCocone (s₀) F (H)) (op i)

def strictDirectImageSectionNat : push f R ⋙ (Φ).sheafFiber ⟶
    arithmeticPullback (s₀) M ⋙ (sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (V)) where
  app F := strictDirectImageSectionMap t f F
  naturality {F G} h := by
    let D := (Functor.Elements.π (Φ).fiber).op ⋙ ((push f R).obj F).obj
    have col := (Functor.Final.isColimitWhiskerEquiv (chartInclusion t).op _).symm
      ((Φ).isColimitPresheafFiberCocone ((push f R).obj F).obj)
    apply col.hom_ext
    intro i
    let v := (chartInclusion t).obj i.unop
    let k := etaleStageLeg (N) (c₀) i.unop
    let src := (push f R).map h
    let b := (arithmeticPullback (s₀) M).map h
    change (Φ).toPresheafFiber v.obj v.val _ ≫ (Φ).presheafFiber.map src.hom ≫ strictDirectImageSectionMap t f G =
      (Φ).toPresheafFiber v.obj v.val _ ≫ strictDirectImageSectionMap t f F ≫ b.hom.app _
    have left := (Φ).toPresheafFiber_naturality src.hom v.obj v.val
    have lg := strictDirectImageSectionMap_stage t f G i.unop
    have lf := strictDirectImageSectionMap_stage t f F i.unop
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) left).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) lg).trans ((chartSection_coeff _ h k).trans
        ((congrArg (· ≫ _) lf.symm).trans (Category.assoc _ _ _))))))

/-- The original direct-image stalk and the strict-fibre section functor
are naturally isomorphic in the coefficients on an affine source. -/
def strictDirectImageSectionIso [IsAffine T] [IsAffineHom f] :
    push f R ⋙ (Φ).sheafFiber ≅ arithmeticPullback (s₀) M ⋙
      (sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (V)) := by
  have (F : Sheaf T.smallEtaleTopology M) : IsIso ((strictDirectImageSectionNat (R := R) t f).app F) :=
    strictDirectImageSectionMap_isIso t f F
  let a := strictDirectImageSectionNat (R := R) t f
  exact NatIso.ofComponents (fun F ↦ asIso (a.app F)) (fun h ↦ a.naturality h)

/-- At every degree the original higher direct-image stalk is the right
derived functor, on the source site, of sections after strict localization. -/
@[no_expose] def strictDirectImageDerivedSections [IsAffine T] [IsAffineHom f] (q : ℕ) :
    (push f R).rightDerived q ⋙ (Φ).sheafFiber ≅ (arithmeticPullback (s₀) M ⋙
      (sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (V))).rightDerived q := by
  have : ((Φ).sheafFiber (A := M)).Additive := (Φ).sheafFiber.additive_of_preserves_binary_products
  exact EtaleBaseChange.exactPostcomp _ _ _ (strictDirectImageSectionIso t f) q

set_option maxHeartbeats 800000 in
/-- The strict-local stalk formula in every degree follows from the affine Čech
acyclicity of the strict-local inverse images of injective sheaves. -/
@[no_expose] def strictDirectImageCohomologyOfCech [IsAffine T] [IsAffineHom f]
    (h : ∀ (I : Sheaf T.smallEtaleTopology M) [Injective I], affineCechAcyclic R ((arithmeticPullback (s₀) M).obj I)) (q : ℕ) :
    (push f R).rightDerived q ⋙ (Φ).sheafFiber ≅ arithmeticPullback (s₀) M ⋙
      ((sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (V))).rightDerived q := by
  let sec := (sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (V))
  have : IsAffine (c₀).pt.left := Scheme.isAffine_of_isLimit (strictFibreCone t f) (strictFibreIsLimit t f)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (s₀)
  have : ((Φ).sheafFiber (A := M)).Additive := (Φ).sheafFiber.additive_of_preserves_binary_products
  refine EtaleBaseChange.DerivedComparison.isoOfAcyclicResolutions (push f R) (Φ).sheafFiber (arithmeticPullback (s₀) M) sec (strictDirectImageSectionIso t f) ?_ q
  intro A I J u _
  exact EtaleBaseChange.map_quasiIso_on_acyclicClass sec (affineCechAcyclic (Z := (c₀).pt.left) R)
    (affineCechAcyclic_injective R 0) (fun _ _ a b ↦ affineCechAcyclic_biprod _ _ a b)
    (fun S hs h₁ h₂ ↦ affineCechAcyclic_quotient S hs h₁ h₂)
    (fun S hs h₁ _ ↦ affineCech_sections_shortExact S hs h₁) u
    (fun n ↦ h (I.cocomplex.X n)) (fun n ↦ affineCechAcyclic_injective R (J.cocomplex.X n))
end DimensionGrowth.EtaleField
