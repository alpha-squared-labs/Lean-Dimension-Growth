/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCompactConcentration
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseGraphCompactification

/-! Compatible compactifications of a composable pair, constructed from
any absolute compactification of the source and any one of the parameters. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U B S : Scheme.{0}} (f : U ⟶ B) (g : B ⟶ S)
    (M : TauCeti.Compactification (f ≫ g)) (D : TauCeti.Compactification g)

include M in
/-- Close the graph of the original source over the proper parameter
model, then restrict its projection to the parameter interior. The square is
cartesian even when either of the marked opens is empty or nonaffine. -/
theorem compatibleParameterGraph :
    ∃ (C : TauCeti.Compactification f) (W : Scheme.{0}) (a : C.Xbar ⟶ W)
      (_ : IsOpenImmersion a) (_ : QuasiCompact a) (p : W ⟶ D.Xbar) (_ : IsProper p),
      IsPullback C.p a D.j p := by
  let v := pullback.lift M.j (f ≫ D.j) (M.obj.ι_π.trans (by rw [Category.assoc,D.obj.ι_π]))
  let l := pullback.fst M.p D.p
  let r := pullback.snd M.p D.p
  have hl : v ≫ l = M.j := pullback.lift_fst ..
  have hr : v ≫ r = f ≫ D.j := pullback.lift_snd ..
  have : IsImmersion (v ≫ l) := hl ▸ inferInstanceAs (IsImmersion M.j)
  have : IsImmersion v := IsImmersion.of_comp v l
  have : QuasiCompact (v ≫ l) := hl ▸ inferInstanceAs (QuasiCompact M.j)
  have : QuasiCompact v := QuasiCompact.of_comp v l
  let p := v.imageι ≫ r
  have w : v.toImage ≫ p = f ≫ D.j := by rw [show p = v.imageι ≫ r from rfl,← Category.assoc,v.toImage_imageι,hr]
  let i := pullback.lift v.toImage f w
  let a := pullback.fst p D.j
  let b := pullback.snd p D.j
  have hi : i ≫ a = v.toImage := pullback.lift_fst ..
  have : IsOpenImmersion (i ≫ a) := hi ▸ inferInstanceAs (IsOpenImmersion v.toImage)
  have : IsOpenImmersion i := IsOpenImmersion.of_comp i a
  have : QuasiCompact (i ≫ a) := hi ▸ inferInstanceAs (QuasiCompact v.toImage)
  have : QuasiCompact i := QuasiCompact.of_comp i a
  let C := TauCeti.Compactification.ofHom i b (f := f) (pullback.lift_snd ..)
  exact ⟨C,_,a,inferInstance,inferInstance,p,inferInstance,(IsPullback.of_hasPullback p D.j).flip⟩

end DimensionGrowth.EndpointOrthogonality
