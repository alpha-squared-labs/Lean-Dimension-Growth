/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.Core
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### Étale locality -/

section EtaleCover

variable {X S X' S' Y T : Scheme.{u}} {f : X ⟶ S} {ι : Type u} {U V : ι → Scheme.{u}}
  {u : ∀ i, U i ⟶ X} {v : ∀ i, V i ⟶ S} (fᵢ : ∀ i, U i ⟶ V i)
  (hfac : ∀ i, fᵢ i ≫ v i = u i ≫ f) {s : S' ⟶ S} {p : X' ⟶ X} {f' : X' ⟶ S'}
  (hp : IsPullback p f' f s) {g : T ⟶ S'} {h : Y ⟶ X'} {e : Y ⟶ T} (sq : IsPullback h e f' g)

include hfac hp in
/-- The base change `Uᵢ ×_X X' ⟶ Vᵢ ×_S S'` of a factorization `uᵢ ≫ f = fᵢ ≫ vᵢ` along a base
change `X' = X ×_S S'`. -/
def baseChangedFactorization (i : ι) : pullback (u i) p ⟶ pullback (v i) s :=
  pullback.lift (pullback.fst (u i) p ≫ fᵢ i) (pullback.snd (u i) p ≫ f') (by
    rw [Category.assoc, hfac, ← Category.assoc, pullback.condition, Category.assoc, hp.w,
      Category.assoc])

/-- The first projection of `baseChangedFactorization` is `pullback.fst (u i) p ≫ fᵢ i`. -/
theorem baseChangedFactorization_fst (i : ι) :
    baseChangedFactorization fᵢ hfac hp i ≫ pullback.fst (v i) s =
      pullback.fst (u i) p ≫ fᵢ i :=
  pullback.lift_fst _ _ _

/-- The second projection of `baseChangedFactorization` is `pullback.snd (u i) p ≫ f'`. -/
theorem baseChangedFactorization_snd (i : ι) :
    baseChangedFactorization fᵢ hfac hp i ≫ pullback.snd (v i) s =
      pullback.snd (u i) p ≫ f' :=
  pullback.lift_snd _ _ _

/-- The base changed factorization is the base change of `fᵢ`:
`Uᵢ ×_X X' = Uᵢ ×_{Vᵢ} Vᵢ ×_S S'`. -/
theorem isPullback_baseChangedFactorization (i : ι) :
    IsPullback (pullback.fst (u i) p) (baseChangedFactorization fᵢ hfac hp i) (fᵢ i)
      (pullback.fst (v i) s) := by
  have hout : IsPullback (pullback.fst (u i) p)
      (baseChangedFactorization fᵢ hfac hp i ≫ pullback.snd (v i) s) (fᵢ i ≫ v i) s := by
    rw [baseChangedFactorization_snd, hfac]
    exact (IsPullback.of_hasPullback (u i) p).paste_vert hp
  exact IsPullback.of_bot hout (baseChangedFactorization_fst fᵢ hfac hp i).symm
    (IsPullback.of_hasPullback (v i) s)

/-- The diagonal `Uᵢ ×_X Y ⟶ (Vᵢ ×_S S') ×_{S'} T` of the `i`-th local square of Stacks 0EZR. -/
def localSquareDiagonal (i : ι) :
    pullback (pullback.snd (u i) p) h ⟶ pullback (pullback.snd (v i) s) g :=
  pullback.lift (pullback.fst (pullback.snd (u i) p) h ≫ baseChangedFactorization fᵢ hfac hp i)
    (pullback.snd (pullback.snd (u i) p) h ≫ e) (by
      rw [Category.assoc, baseChangedFactorization_snd, ← Category.assoc, pullback.condition,
        Category.assoc, sq.w, Category.assoc])

/-- The `i`-th local square of Stacks 0EZR is cartesian. -/
theorem isPullback_localSquare (i : ι) :
    IsPullback (pullback.fst (pullback.snd (u i) p) h) (localSquareDiagonal fᵢ hfac hp sq i)
      (baseChangedFactorization fᵢ hfac hp i) (pullback.fst (pullback.snd (v i) s) g) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (pullback.snd (v i) s) g)
  rw [localSquareDiagonal, pullback.lift_snd, baseChangedFactorization_snd]
  exact (IsPullback.of_hasPullback (pullback.snd (u i) p) h).paste_vert sq

end EtaleCover

private abbrev SquareProperty := ∀ {X Y S T : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T)
  (g : T ⟶ S),
  h ≫ f = e ≫ g → Sheaf (smallEtaleTopology T) Ab.{u + 1} → ℕ → Prop

private def AllSquares (P : SquareProperty.{u}) {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) : Prop :=
  ∀ {S' X' T Y : Scheme.{u}} (s : S' ⟶ S) (p : X' ⟶ X) (f' : X' ⟶ S') (_hp : IsPullback p f' f s)
    (g : T ⟶ S') (h : Y ⟶ X') (e : Y ⟶ T) (sq : IsPullback h e f' g) [QuasiCompact g]
      [QuasiSeparated g]
    (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}),
    (∀ (W : T.Etale) (x : F.obj.obj (Opposite.op W)), n • x = 0) → ∀ q : ℕ, P f' h e g sq.w F q

private def IsoSquare : SquareProperty.{u} := fun f h e g w F q ↦
  IsIso ((higherBaseChangeMapAb f g h e w q).app F)

private theorem isoSquare_iff {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) :
    AllSquares IsoSquare f n ↔ BaseChangeAllDegrees f n := by
  constructor
  · intro H
    apply BaseChangeAllDegrees.of_isIso
    exact H
  · intro H S' X' T Y s p f' hp g h e sq _ _ F hF q
    exact H.isIso s p f' hp g h e sq F hF q

private theorem allSquares_of_cover (P : SquareProperty.{u})
    (loc : ∀ (D : EtaleLocalBaseChangeData.{u, u} Ab.{u + 1}) (q : ℕ),
      (∀ i : D.I, P (D.f_i i) (D.h_i i) (D.e_i i) (D.g_i i) (D.local_cartesian i).w
        ((smallEtalePullbackAb (D.toT_i i)).obj D.F) q) → P D.f D.h D.e D.g D.cartesian.w D.F q)
    {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) {ι : Type u} (U V : ι → Scheme.{u})
    (u : ∀ i, U i ⟶ X) (v : ∀ i, V i ⟶ S) (fᵢ : ∀ i, U i ⟶ V i)
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (u i)) [∀ i, Etale (u i)] [∀ i, Etale (v i)]
    (hfac : ∀ i, fᵢ i ≫ v i = u i ≫ f) (H : ∀ i, AllSquares P (fᵢ i) n) :
    AllSquares P f n := by
  intro S' X' T Y s p f' hp g h e sq _ _ F hF q
  have hcov' : Presieve.ofArrows (fun i => pullback (u i) p) (fun i => pullback.snd (u i) p) ∈
      Scheme.etalePrecoverage X' := by
    refine ofArrows_mem_etalePrecoverage_iff.2 ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, y, hy⟩ := hcov (p x)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    exact ⟨i, z, hz⟩
  let D : EtaleLocalBaseChangeData.{u, u} Ab.{u + 1} :=
    { X := X', Y := Y, S := S', T := T, f := f', h := h, e := e, g := g, cartesian := sq
      I := ι, U := fun i => pullback (u i) p, u := fun i => pullback.snd (u i) p
      cover := hcov'
      V := fun i => pullback (v i) s, v := fun i => pullback.snd (v i) s
      etale_v := fun _ => inferInstance
      f_i := baseChangedFactorization fᵢ hfac hp
      factorization := baseChangedFactorization_snd fᵢ hfac hp
      Y_i := fun i => pullback (pullback.snd (u i) p) h
      h_i := fun i => pullback.fst (pullback.snd (u i) p) h
      toY_i := fun i => pullback.snd (pullback.snd (u i) p) h
      upper_cartesian := fun i => IsPullback.of_hasPullback _ _
      T_i := fun i => pullback (pullback.snd (v i) s) g
      g_i := fun i => pullback.fst (pullback.snd (v i) s) g
      toT_i := fun i => pullback.snd (pullback.snd (v i) s) g
      lower_cartesian := fun i => IsPullback.of_hasPullback _ _
      e_i := localSquareDiagonal fᵢ hfac hp sq
      e_i_compatible := fun i => pullback.lift_snd _ _ _
      local_cartesian := isPullback_localSquare fᵢ hfac hp sq
      F := F }
  exact loc D q fun i => H i (pullback.fst (v i) s) (pullback.fst (u i) p)
    (baseChangedFactorization fᵢ hfac hp i) (isPullback_baseChangedFactorization fᵢ hfac hp i)
    _ _ _ (isPullback_localSquare fᵢ hfac hp sq i) _ (zsmul_pullbackAb_eq_zero _ F n hF) q

/-- **`BC(f, n, q)` in every degree is étale local** (Stacks 0EZR). Let `{uᵢ : Uᵢ ⟶ X}` be an
étale covering such that each `uᵢ ≫ f` factors as `fᵢ ≫ vᵢ` with `vᵢ : Vᵢ ⟶ S` étale. If every
`fᵢ` satisfies `BC(fᵢ, n, q)` in every degree, so does `f`. Over a base change `S' ⟶ S` the
covering and the factorizations base change, and each local square of Stacks 0EZR is a diagram
over `fᵢ`. -/
theorem BaseChangeAllDegrees.of_etaleCover (h0EZR : EtaleLocalHigherBaseChange.{u})
    {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) {ι : Type u} (U V : ι → Scheme.{u})
    (u : ∀ i, U i ⟶ X) (v : ∀ i, V i ⟶ S) (fᵢ : ∀ i, U i ⟶ V i)
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (u i)) [∀ i, Etale (u i)] [∀ i, Etale (v i)]
    (hfac : ∀ i, fᵢ i ≫ v i = u i ≫ f) (H : ∀ i, BaseChangeAllDegrees (fᵢ i) n) :
    BaseChangeAllDegrees f n :=
  (isoSquare_iff f n).mp (allSquares_of_cover IsoSquare h0EZR f n U V u v fᵢ hcov hfac
    (fun i ↦ (isoSquare_iff (fᵢ i) n).mpr (H i)))

end Stacks.EtaleCohomology.SmoothBaseChange

end
