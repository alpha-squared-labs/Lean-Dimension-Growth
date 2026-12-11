/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricCard
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! All levels of a ternary quadratic system with empty geometric base have
at most eight rational points, including the zero and exceptional levels. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryQuadratic_baseFreeLevel_card {k : Type} [Field k] [Fintype k]
    (V : Submodule k (Poly k 3)) (hom : ∀ Q∈V,Q.IsHomogeneous 2)
    (free : ∀ t : Vec (Alg k) 3,(∀ Q∈V,eval t (geometric Q)=0) → t=0) (w : Vec k 3) :
    {t : Vec k 3 | ∀ Q∈V,eval t Q=eval w Q}.ncard≤8 := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=3) η
  let W := Submodule.span (Alg k) (geometric '' (V : Set (Poly k 3)))
  have qhom : W≤homogeneousSubmodule (Fin 3) (Alg k) 2 :=
    Submodule.span_le.mpr (by rintro _ ⟨Q,hQ,rfl⟩;exact (hom Q hQ).map η)
  let _ : Module.Finite (Alg k) W := Submodule.finiteDimensional_of_le qhom
  let e := finBasis (Alg k) W
  let G : NormalForms (Alg k) 3 (finrank (Alg k) W) :=
    ⟨fun i ↦ (e i).val,fun i ↦ qhom (e i).property,
      e.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.injective_subtype),0,isHomogeneous_zero _ _ _⟩
  have base : G.base=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p zero
    apply p.rep_ne_zero
    apply free
    have van : W≤(aeval (R:=Alg k) p.rep).toLinearMap.ker := by
      intro Q hQ
      let f := (aeval (R:=Alg k) p.rep).toLinearMap.comp W.subtype
      have hf : f=0 := e.ext (fun i ↦ congrFun (show G.mapValue p.rep=0 from zero) i)
      exact DFunLike.congr_fun hf ⟨Q,hQ⟩
    exact fun Q hQ ↦ van (Submodule.subset_span ⟨Q,hQ,rfl⟩)
  let Z := {t : Vec k 3 | ∀ Q∈V,eval t Q=eval w Q}
  have maps : Set.MapsTo lift Z (G.fiber (G.mapValue (lift w))) := by
    intro t ht
    let f := (aeval (R:=Alg k) (lift t)).toLinearMap-(aeval (R:=Alg k) (lift w)).toLinearMap
    have val (x : Vec k 3) (Q : Poly k 3) : eval (lift x) (geometric Q)=η (eval x Q) :=
      (eval_map ..).trans (eval₂_comp η x Q).symm
    have van : W≤f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Q,hQ,rfl⟩
      change eval (lift t) (geometric Q)-eval (lift w) (geometric Q)=0
      rw [val,val,ht Q hQ,sub_self]
    exact funext fun i ↦ sub_eq_zero.mp (van (e i).property)
  have inj : Function.Injective lift := fun x y eq ↦ funext fun i ↦ η.injective (congrFun eq i)
  exact (Set.ncard_le_ncard_of_injOn _ maps inj.injOn (G.baseFree_fibre_finite base _)).trans (G.baseFree_fibre_card base _)

theorem quadricRadical_baseFreeCompatible_card {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (free : ∀ t : Vec (Alg k) 3,(∀ a : M.mulVecLin.ker,eval t (geometric (quadricRadicalOutputMap M B a))=0) → t=0)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤8 := by
  let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
  change S.card≤8
  rcases S.eq_empty_or_nonempty with emp|hit
  · simp [emp]
  obtain ⟨w,cap,_⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
  exact cap.trans (ternaryQuadratic_baseFreeLevel_card _ (quadricRadicalOutput_homogeneous M B bh)
    (fun t van ↦ free t (fun a ↦ van _ ⟨a,rfl⟩)) w)

end DimensionGrowth
