/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.Core
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.Identity
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

attribute [local instance] HasDerivedCategory.standard



private abbrev identityCoverData {X Y S T : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X)
    (e : Y ⟶ T) (g : T ⟶ S) (sq : IsPullback h e f g) [Etale f]
    (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}) : EtaleLocalBaseChangeData.{u, u} Ab.{u + 1} :=
    { X := X, Y := Y, S := S, T := T, f := f, h := h, e := e, g := g, cartesian := sq
      I := PUnit, U := fun _ => X, u := fun _ => 𝟙 X
      cover := ofArrows_mem_etalePrecoverage_iff.2
          ⟨fun x => ⟨PUnit.unit, x, rfl⟩, fun _ => inferInstance⟩
      V := fun _ => X, v := fun _ => f, etale_v := fun _ => inferInstance
      f_i := fun _ => 𝟙 X, factorization := fun _ => rfl
      Y_i := fun _ => Y, h_i := fun _ => h, toY_i := fun _ => 𝟙 Y
      upper_cartesian := fun _ => IsPullback.id_vert h
      T_i := fun _ => Y, g_i := fun _ => h, toT_i := fun _ => e
      lower_cartesian := fun _ => sq
      e_i := fun _ => 𝟙 Y, e_i_compatible := fun _ => rfl
      local_cartesian := fun _ => IsPullback.id_vert h
      F := F }

/-- Apply locality to the identity covering without unfolding any base-change maps. -/
private theorem identityCover_of_locality
    (P : ∀ {X Y S T : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S),
      h ≫ f = e ≫ g → Sheaf (smallEtaleTopology T) Ab.{u + 1} → ℕ → Prop)
    (L : ∀ (D : EtaleLocalBaseChangeData.{u, u} Ab.{u + 1}) (q : ℕ),
      (∀ i : D.I, P (D.f_i i) (D.h_i i) (D.e_i i) (D.g_i i) (D.local_cartesian i).w
        ((smallEtalePullbackAb (D.toT_i i)).obj D.F) q) → P D.f D.h D.e D.g D.cartesian.w D.F q)
    (I : ∀ {X Y : Scheme.{u}} (h : Y ⟶ X) (w : h ≫ 𝟙 X = 𝟙 Y ≫ h)
      (F : Sheaf (smallEtaleTopology Y) Ab.{u + 1}) (q : ℕ), P (𝟙 X) h (𝟙 Y) h w F q)
    {X Y S T : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (sq : IsPullback h e f g) [Etale f] (F : Sheaf (smallEtaleTopology T) Ab.{u + 1})
    (q : ℕ) : P f h e g sq.w F q :=
  L (identityCoverData f h e g sq F) q fun _ ↦ I h _ ((smallEtalePullbackAb e).obj F) q

/-- **Base change along an étale morphism** (Stacks 0EZR, applied to the covering of `X` by
itself). In a cartesian square whose left vertical morphism `f` is étale, the base change map
`f⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` is an isomorphism for every abelian sheaf `F` and every `q`:
`f` factors as `𝟙 X` followed by the étale `f`, and the local square of that factorization is a
square with identity vertical morphisms. -/
theorem isIso_higherBaseChangeMapAb_of_etale (h0EZR : EtaleLocalHigherBaseChange.{u})
    {X Y S T : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (sq : IsPullback h e f g) [Etale f] (F : Sheaf (smallEtaleTopology T) Ab.{u + 1})
    (q : ℕ) : IsIso ((higherBaseChangeMapAb f g h e sq.w q).app F) := by
  exact identityCover_of_locality (fun f h e g w F q ↦ IsIso ((higherBaseChangeMapAb f g h e w
    q).app F))
    h0EZR (fun h w F q ↦ isIso_higherBaseChangeMapAb_id h w q F) f h e g sq F q

/-- **An étale morphism satisfies `BC(f, n, q)` in every degree**: every base change of an étale
morphism is étale. -/
theorem baseChangeAllDegrees_of_etale (h0EZR : EtaleLocalHigherBaseChange.{u})
    {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] (n : ℤ) : BaseChangeAllDegrees f n := by
  refine BaseChangeAllDegrees.of_isIso fun s p f' hp g h e sq _ _ F _ q => ?_
  have : Etale f' := MorphismProperty.of_isPullback hp ‹Etale f›
  exact isIso_higherBaseChangeMapAb_of_etale h0EZR f' h e g sq F q

end Stacks.EtaleCohomology.SmoothBaseChange

end
