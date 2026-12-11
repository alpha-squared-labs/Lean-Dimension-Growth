/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineConstantFrobenius
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCompactConstants

/-! Frobenius on the free coordinate for arbitrary finite binary coefficient
modules. The endomorphism is pulled back on the projective line and on its
actual extension by zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private theorem coordinates_detect {R : Type} [Field R] (F : ModuleCat.{0} R ⥤ Ab) [F.Additive]
    {W : ModuleCat.{0} R} [Module.Finite R W] {A : Ab} (a b : A ⟶ F.obj W)
    (h : ∀ l : W ⟶ ModuleCat.of R R, a ≫ F.map l = b ≫ F.map l) : a = b := by
  let v (_ : Fin (Module.finrank R W)) := ModuleCat.of R R
  let e := (Module.finBasis R W).equivFun.toModuleIso ≪≫ (ModuleCat.piIsoPi v).symm
  have : PreservesLimit (Discrete.functor v) F := preservesProduct_of_preservesBiproduct F
  apply (cancel_mono (F.map e.hom)).mp
  apply (isLimitOfPreserves F (limit.isLimit (Discrete.functor v))).hom_ext
  rintro ⟨i⟩
  change (a ≫ F.map e.hom) ≫ F.map (Pi.π _ i) = (b ≫ F.map e.hom) ≫ F.map (Pi.π _ i)
  simpa only [Category.assoc, ← F.map_comp] using h (e.hom ≫ Pi.π _ i)

private theorem constantChange {X Y : Scheme.{0}} (a : X ≅ Y) {A B : Ab} (h : A ⟶ B) :
    (constantSheaf X.smallEtaleTopology Ab).map h ≫ isoRestrictionConstant a Ab B =
      isoRestrictionConstant a Ab A ≫ (isoRestriction a Ab).map ((constantSheaf Y.smallEtaleTopology Ab).map h) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ ((isoRestriction a Ab).obj _).property
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro z
  have lit {T : Scheme.{0}} (W : T.Etaleᵒᵖ) (v : A) :
      (((constantSheaf T.smallEtaleTopology Ab).map h).hom.app W) (constantTateLiteral A W v) =
        constantTateLiteral B W (h v) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).map h)) W) v).symm
  have pull (M : Ab) (W : X.Etaleᵒᵖ) (v : M) :
      (isoRestrictionConstant a Ab M).hom.app W (constantTateLiteral M W v) =
        constantTateLiteral M ((openSite a.hom).op.obj W) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift X.smallEtaleTopology
      (Functor.whiskerLeft (openSite a.hom).op (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M))) _) W) v
  change (isoRestrictionConstant a Ab B).hom.app V
      ((((constantSheaf X.smallEtaleTopology Ab).map h).hom.app V) (constantTateLiteral A V z)) =
    ((constantSheaf Y.smallEtaleTopology Ab).map h).hom.app _
      ((isoRestrictionConstant a Ab A).hom.app V (constantTateLiteral A V z))
  rw [lit,pull,pull,lit]

variable (k : Type) [Field k] [Fintype k]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Alg k))
local notation "a" => pencilLineConstantIso (geometricConstantFrobenius k)
local notation "r" => isoRestriction (a) Ab
local notation "c" => isoRestrictionConstant (a) Ab (AddCommGrpCat.of (ULift.{0} ℤ))
local notation "u" V:arg => isoRestrictionConstant (a) Ab V
local notation "C" => constantSheaf (P).smallEtaleTopology Ab
local notation "H" => Sheaf.functorH.{0} (P).smallEtaleTopology 2
local notation "q" => Fintype.card k

/-- Geometric Frobenius on the complete line with any constant abelian coefficient. -/
def projectiveLineCoefficientFrobenius (V : Ab) : (H).obj ((C).obj V) ⟶ (H).obj ((C).obj V) :=
  AddCommGrpCat.ofHom ((Sheaf.H.map (inv (u V)) 2).comp (Sheaf.H.pullback (r) (c) ((C).obj V) 2))

/-- Changing the constant coefficient commutes with geometric Frobenius pullback. -/
theorem projectiveLineCoefficientFrobenius_natural {A B : Ab} (h : A ⟶ B) :
    projectiveLineCoefficientFrobenius k A ≫ (H).map ((C).map h) = (H).map ((C).map h) ≫ projectiveLineCoefficientFrobenius k B := by
  apply AddCommGrpCat.ext
  intro z
  have e : inv (u A) ≫ (C).map h = (r).map ((C).map h) ≫ inv (u B) := by
    rw [IsIso.inv_comp_eq,← Category.assoc,← constantChange,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  change Sheaf.H.map ((C).map h) 2 (Sheaf.H.map (inv (u A)) 2 _) = Sheaf.H.map (inv (u B)) 2 _
  rw [← Sheaf.H.map_comp_apply,e,Sheaf.H.map_comp_apply,← Sheaf.H.pullback_naturality]
  rfl

local notation "R" => ZMod 2
local notation "D" => forget₂ (ModuleCat.{0} (R)) Ab
variable (N : ModuleCat.{0} (R)) [Module.Finite (R) N] (odd : (2 : Alg k) ≠ 0)
include odd in
private theorem completeAction_eq : projectiveLineCoefficientFrobenius k ((D).obj N) = (q) • 𝟙 _ := by
  let F := (D) ⋙ (C) ⋙ (H)
  have : F.Additive := inferInstanceAs ((D) ⋙ (C) ⋙ (H)).Additive
  apply coordinates_detect F (projectiveLineCoefficientFrobenius k ((D).obj N)) ((q) • 𝟙 _)
  intro l
  let g := (D).map l
  have z : projectiveLineCoefficientFrobenius k ((D).obj (ModuleCat.of (ZMod 2) (ZMod 2))) = (q) • 𝟙 _ := by
    apply AddCommGrpCat.ext
    exact projectiveLineConstantFrobenius_eq 2 k (by decide) odd
  change projectiveLineCoefficientFrobenius k ((D).obj N) ≫ (H).map ((C).map g) = ((q) • 𝟙 _) ≫ (H).map ((C).map g)
  rw [projectiveLineCoefficientFrobenius_natural,z,Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.comp_id,Category.id_comp]

local notation "j" => parameterLineChart (Alg k)
local notation "G" => (C).obj ((D).obj N)
local notation "pres" => (fun x ↦ (projectiveFieldMap_chart_mem (geometricConstantFrobenius k).toRingHom x).symm)

include odd in
/-- Actual geometric Frobenius pullback on degree two with any finite binary
vector space of constant coefficients is multiplication by the residue-field cardinality. -/
theorem closedLineConstant_frobenius_top (x : compactCohomology (j) (openIntegralModel (j) (G)) 2) :
    compactCohomologyPullback (j) (a) (pres) (G) (asIso (u ((D).obj N))).symm 2 x = (q) • x := by
  let e := affineLineCompactRestriction (Alg k) (G) 0
  apply e.injective
  change affineLineCompactRestriction (Alg k) (G) 0 _ = e ((q) • x)
  rw [affineLineCompactRestriction_apply,map_nsmul]
  have cmp := punctureInclusion_compactPullback (j) (a) (pres) (G) (asIso (u ((D).obj N))).symm 2 x
  have act := ConcreteCategory.congr_hom (completeAction_eq k N odd) (Sheaf.H.map (punctureInclusion (j) (G)) 2 x)
  exact cmp.trans (act.trans (congrArg ((q) • ·) (affineLineCompactRestriction_apply (Alg k) (G) 0 x).symm))

section Modules
variable (Λ : Type) [Field Λ] [Finite Λ] [CharP Λ 2] (W : ModuleCat.{0} Λ) [Module.Finite Λ W]
local notation "T" => standardLineProjectiveCompactification (Alg k)
local notation "U" => Spec (.of (Polynomial (Alg k)))
local notation "V" => (forget₂ (ModuleCat.{0} Λ) Ab).obj W
local notation "L" => (constantSheaf (U).smallEtaleTopology (ModuleCat.{0} Λ)).obj W
local notation "Hc" => compactCohomology (T).j (L) 2
local notation "B" => (C).obj (V)

private def constantCompactCompletion :
    (Hc) ≃+ Sheaf.H.{0} (B) 2 := by
  let K := Alg k
  have : IsIntegral P := lineIntegral K
  have : IsProper (lineBase K) := lineProper K
  have : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
  have fin : Finite {x : P // x ∉ Set.range (T).j} := by
    rw [standardLineProjective_chart]
    apply Finite.of_injective (fun _ ↦ ())
    intro x y _
    exact Subtype.ext (((notMem_parameterLineChart_iff _ _).mp x.property).trans
      ((notMem_parameterLineChart_iff _ _).mp y.property).symm)
  letI : Finite {x : (T).Xbar // x ∉ Set.range (T).j} := fin
  exact AddEquiv.ofBijective (Sheaf.H.map (compactConstantInclusion (T).j W) 2)
    (compactConstantCohomology_finiteBoundary (T).j (lineBase K) W 0)

/-- The geometric Frobenius endomorphism on the actual compact top cohomology
with the original finite-field module coefficients. The comparison with the
proper line is the map induced by the extension-by-zero counit. -/
@[no_expose] def closedLineModuleFrobenius :
    (Hc) →+ (Hc) :=
  let e := constantCompactCompletion k Λ W
  e.symm.toAddMonoidHom.comp ((projectiveLineCoefficientFrobenius k (V)).hom.comp e.toAddMonoidHom)

private theorem scalarAction_apply (A : Ab) (n : ℕ) (g : A ⟶ A) (eq : g = n • 𝟙 A) (z : A) :
    g z = n • z := by
  rw [eq]
  rfl

include odd in
/-- The untwisted top action for the original finite coefficient field and any
finite-dimensional coefficient module is the Tate factor q on every class. -/
theorem closedLineModuleFrobenius_eq (x : Hc) :
    closedLineModuleFrobenius k Λ W x = (q) • x := by
  let : Algebra (ZMod 2) Λ := ZMod.algebra _ _
  let h' := (algebraMap (ZMod 2) Λ)
  let N' := (ModuleCat.restrictScalars h').obj W
  have : Finite W := Finite.of_equiv _ (Module.finBasis Λ W).equivFun.symm.toEquiv
  have : Finite N' := inferInstanceAs (Finite W)
  have eq : projectiveLineCoefficientFrobenius k (V) = (q) • 𝟙 _ := completeAction_eq k N' odd
  let e := constantCompactCompletion k Λ W
  apply e.injective
  change e (e.symm ((projectiveLineCoefficientFrobenius k (V)) (e x))) = e ((q) • x)
  rw [AddEquiv.apply_symm_apply,map_nsmul]
  exact scalarAction_apply ((H).obj (B)) (q) (projectiveLineCoefficientFrobenius k (V)) eq (e x)
end Modules

end DimensionGrowth.EndpointOrthogonality
