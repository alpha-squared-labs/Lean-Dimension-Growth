/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugatePencilPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.FieldTheory.Finite.Extension

/-! The field of definition of each member of the residual pair. The
two geometric spans are exchanged by the original Frobenius and have
original-coordinate frames over the quadratic extension. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

private theorem planeFieldExtension_of_chart {K E : Type} [Field K] [Field E] [Algebra E K]
    {r s : ℕ} (U : Submodule K (Vec K n)) (e : Fin r ⊕ Fin s ≃ Fin n) (c : Vec K (r*s))
    (chart : (U : Set (Vec K n))=chartSection e c) (dim : finrank K U=r)
    (entries : ∀ i,c i∈Set.range (algebraMap E K)) :
    planeFieldExtension K (planeFieldPoints E U)=U := by
  choose w hw using entries
  let P := LinearMap.range (chartSectionMap e w)
  have inside : planeFieldExtension K P≤U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [chart,←show extendVec (algebraMap E K) w=c from funext hw]
    exact chartSection_extend _ e w x ((chartSectionMap_range e w).le hx)
  have eq : planeFieldExtension K P=U := Submodule.eq_of_le_of_finrank_eq inside
    ((planeFieldExtension_finrank P).trans ((LinearMap.finrank_range_of_inj (chartSectionMap_injective e w)).trans
      ((Module.finrank_fin_fun E).trans dim.symm)))
  rw [←eq,planeFieldPoints_extension]

omit [Fintype k] in
private theorem planeFieldExtension_of_frobenius {E : Type} [Field E] [Fintype E] [Algebra E (Alg k)]
    (U : Submodule (Alg k) (Vec (Alg k) n)) (σ : Alg k ≃ₐ[k] Alg k)
    (stable : geometricPlaneAction n σ U=U) (power : ∀ x,σ x=x → x^Fintype.card E=x) :
    planeFieldExtension (Alg k) (planeFieldPoints E U)=U := by
  let r := finrank (Alg k) U
  let s := n-r
  have rn : r≤n := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun _)
  obtain ⟨e,c,base,_⟩ := subspace_frameChart (r:=r) (s:=s) (by dsimp [s];omega) U rfl
  have chart : (U : Set _)=chartSection e c := base ▸ chartSectionMap_range e c
  have fixed : extendVec σ.toRingHom c=c := chartSection_injective e (calc
    _ = extendVec σ.toRingHom '' chartSection e c := (chart_image_aut e c σ).symm
    _ = (U : Set _) := chart ▸ congrArg SetLike.coe stable
    _ = _ := chart)
  apply planeFieldExtension_of_chart U e c chart rfl
  intro i
  apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
  exact power _ (congrFun fixed i)

/-- The Frobenius orbit splits over every embedded extension of even degree. -/
theorem conjugatePlanePair_splitOfSwap {E : Type} [Field E] [Algebra k E] [FiniteDimensional k E]
    [Algebra E (Alg k)] (U V : Submodule (Alg k) (Vec (Alg k) n))
    (swapU : geometricPlaneAction n (FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)) U=V)
    (swapV : geometricPlaneAction n (FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)) V=U)
    (degree : Even (finrank k E)) :
    planeFieldExtension (Alg k) (planeFieldPoints E U)=U ∧
    planeFieldExtension (Alg k) (planeFieldPoints E V)=V := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
  let _ : Fintype E := @Fintype.ofFinite _ (Module.finite_of_finite k)
  let τ := σ.trans σ
  have twice (W : Submodule (Alg k) (Vec (Alg k) n)) :
      geometricPlaneAction n τ W=geometricPlaneAction n σ (geometricPlaneAction n σ W) := by
    apply SetLike.coe_injective
    change extendVec (n:=n) τ.toRingHom '' (W : Set (Vec (Alg k) n))=
      extendVec (n:=n) σ.toRingHom '' (extendVec (n:=n) σ.toRingHom '' (W : Set (Vec (Alg k) n)))
    rw [Set.image_image]
    rfl
  have power (x : Alg k) (fixed : τ x=x) : x^Fintype.card E=x := by
    obtain ⟨m,hm⟩ := degree
    rw [Module.card_eq_pow_finrank (K:=k) (V:=E),show finrank k E=2*m by omega,pow_mul]
    have step : x^(Fintype.card k^2)=x := by rw [pow_two,pow_mul];exact fixed
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,ih,step]
  exact ⟨planeFieldExtension_of_frobenius U τ (by rw [twice,swapU,swapV]) power,
    planeFieldExtension_of_frobenius V τ (by rw [twice,swapV,swapU]) power⟩

/-- For any even-degree finite extension embedded in the geometric field,
both members of the pair descend to that extension in the original
coordinates. The ground Frobenius exchanges the two. -/
theorem conjugatePlanePair_evenDefinition (U V : Submodule (Alg k) (Vec (Alg k) n))
    (orbit : ∀ σ : Alg k ≃ₐ[k] Alg k,
      (geometricPlaneAction n σ U=U ∧ geometricPlaneAction n σ V=V) ∨
      (geometricPlaneAction n σ U=V ∧ geometricPlaneAction n σ V=U))
    (moved : ¬∃ W : Submodule k (Vec k n),baseSpace W=U) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
    geometricPlaneAction n σ U=V ∧ geometricPlaneAction n σ V=U ∧
    ∀ (E : IntermediateField k (Alg k)) [FiniteDimensional k E],Even (finrank k E) →
      planeFieldExtension (Alg k) (planeFieldPoints E U)=U ∧
      planeFieldExtension (Alg k) (planeFieldPoints E V)=V := by
  intro σ
  have swap := (orbit σ).resolve_left (fun fixed ↦ moved
    ⟨planeFieldPoints k U,planeFieldExtension_of_frobenius (E:=k) U σ fixed.1 (fun _ h ↦ h)⟩)
  refine ⟨swap.1,swap.2,?_⟩
  intro E _ degree
  exact conjugatePlanePair_splitOfSwap U V swap.1 swap.2 degree

theorem nineConjugateSharedRootFlag_quadraticDefinition [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)}
    {A S : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A S (baseSpace H) 6)
    (res : nineConjugateSharedRootFlag F H S) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
    ∃ S' : Submodule (Alg k) (Vec (Alg k) 9),S'≠S ∧
      geometricPlaneAction 9 σ S=S' ∧ geometricPlaneAction 9 σ S'=S ∧
      ∀ (E : IntermediateField k (Alg k)) [FiniteDimensional k E],Even (finrank k E) →
        planeFieldExtension (Alg k) (planeFieldPoints E S)=S ∧
        planeFieldExtension (Alg k) (planeFieldPoints E S')=S' := by
  obtain ⟨moved,_,_,tensor,vanish⟩ := res
  obtain ⟨S',ne,dim,_,union⟩ := sharedRootTensor_zero_pair (hom.map _) flag tensor vanish
  exact ⟨S',ne.symm,conjugatePlanePair_evenDefinition S S'
    (sectionSingularPair_conjugates F H S S' ne dim union) moved⟩

end DimensionGrowth
