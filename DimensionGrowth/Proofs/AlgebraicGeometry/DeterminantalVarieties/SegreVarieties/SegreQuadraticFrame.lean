/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFrobeniusAxes
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianStationary
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.FieldTheory.Finite.Extension

/-! A conjugate pair of binary quotient planes gives coordinates in
the quadratic extension of the original finite field. Pivot coordinates
avoid any choice of conjugation on an arbitrary geometric basis. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

private def chartQuotient {K : Type} [Field K] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    (c : Vec K 4) : Vec K 4 →ₗ[K] Vec K 2 where
  toFun x j := x (e (.inr j)) - ∑ i, x (e (.inl i))*c (finProdFinEquiv (i,j))
  map_add' x y := by funext i;simp [add_mul,Finset.sum_add_distrib];abel
  map_smul' a x := by funext i;simp [mul_sub,mul_assoc,mul_add]

private theorem chartQuotient_kernel {K : Type} [Field K] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (c : Vec K 4) :
    ((chartQuotient e c).ker : Set (Vec K 4)) = chartSection e c := by
  ext x
  change (chartQuotient e c x=0) ↔ _
  simp only [funext_iff]
  exact forall_congr' fun i ↦ sub_eq_zero.trans eq_comm

private theorem chartQuotient_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (c x : Vec K 4) :
    chartQuotient e (extendVec f c) (extendVec f x) = extendVec f (chartQuotient e c x) := by
  funext i
  simp [chartQuotient,extendVec]

private def scalarExtension {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Vec K n →ₗ[K] Vec L n := LinearMap.pi fun i ↦ (Algebra.linearMap K L).comp (LinearMap.proj i)

/-- A binary quotient fixed by the original Frobenius has two linear
coordinate functions over the original finite field. -/
theorem segreFactor_splitQuotient {k : Type} [Field k] [Fintype k]
    (S : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4) (s : Bool)
    (stable : geometricPlaneAction 4 (FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)) (segreFactor S s).ker =
      (segreFactor S s).ker) :
    ∃ (A : Vec k 4 →ₗ[k] Vec k 2) (P : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 2),
      P.ker=(segreFactor S s).ker ∧ ∀ x,P (extendVec (algebraMap k (Alg k)) x)=extendVec (algebraMap k (Alg k)) (A x) := by
  let K := Alg k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  let U := (segreFactor S s).ker
  let ι := algebraMap k K
  have dim := (segreFactor S s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreFactor_surjective S s),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨e,c,base,_⟩ := subspace_frameChart (r:=2) (s:=2) (by decide) U (by
    change finrank (Alg k) (segreFactor S s).ker=2;omega)
  have chart : (U : Set (Vec K 4))=chartSection e c := base ▸ chartSectionMap_range e c
  have fixed : extendVec σ.toRingHom c=c := chartSection_injective e (calc
    _ = extendVec σ.toRingHom '' chartSection e c := (chart_image_aut e c σ).symm
    _ = (U : Set (Vec K 4)) := chart ▸ congrArg SetLike.coe stable
    _ = _ := chart)
  have over (j : Fin 4) : c j∈Set.range ι := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp (congrFun fixed j)
  choose w values using over
  refine ⟨chartQuotient e w,chartQuotient e c,SetLike.coe_injective ((chartQuotient_kernel ..).trans chart.symm),fun x ↦ ?_⟩
  simpa only [show extendVec ι w=c from funext values] using chartQuotient_map ι e w x

/-- If Frobenius exchanges the two binary planes, the four original
variables range bijectively over two coordinates of a quadratic field.
The two quotient maps on original points are conjugate coordinatewise. -/
theorem segreFactor_quadraticFrame {k : Type} [Field k] [Fintype k]
    (S : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
    (swaps : let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
      geometricPlaneAction 4 σ (segreFactor S false).ker = (segreFactor S true).ker ∧
      geometricPlaneAction 4 σ (segreFactor S true).ker = (segreFactor S false).ker) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E) (φ : E →ₐ[k] Alg k),
      finrank k E=2 ∧ ∃ (J : Vec k 4 ≃ₗ[k] Vec E 2) (P Q : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 2),
      P.ker=(segreFactor S false).ker ∧ Q.ker=(segreFactor S true).ker ∧
      ∀ x,P (extendVec (algebraMap k (Alg k)) x)=extendVec φ.toRingHom (J x) ∧
        Q (extendVec (algebraMap k (Alg k)) x)=extendVec φ.toRingHom (hermitianConj k E ∘ J x) := by
  classical
  let K := Alg k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  let ι := algebraMap k K
  let U := (segreFactor S false).ker
  let W := (segreFactor S true).ker
  have dim := (segreFactor S false).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreFactor_surjective S false),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨e,c,base,_⟩ := subspace_frameChart (r:=2) (s:=2) (by decide) U (by
    change finrank (Alg k) (segreFactor S false).ker=2;omega)
  have first : (U : Set (Vec K 4))=chartSection e c := base ▸ chartSectionMap_range e c
  let c' := extendVec σ.toRingHom c
  have second : (W : Set (Vec K 4))=chartSection e c' := calc
    _ = extendVec σ.toRingHom '' (U : Set (Vec K 4)) := (congrArg SetLike.coe swaps.1).symm
    _ = _ := first ▸ chart_image_aut e c σ
  have fixed : extendVec σ.toRingHom c'=c := chartSection_injective e (calc
    _ = extendVec σ.toRingHom '' chartSection e c' := (chart_image_aut e c' σ).symm
    _ = (U : Set (Vec K 4)) := second ▸ congrArg SetLike.coe swaps.2
    _ = _ := first)
  let p := ringChar k
  let : Fact p.Prime := ⟨(FiniteField.card k p).choose_spec.1⟩
  let E := FiniteField.Extension k p 2
  let : Fintype E := Fintype.ofFinite _
  let φ : E →ₐ[k] K := IsAlgClosed.lift
  let : Algebra E K := φ.toRingHom.toAlgebra
  have deg : finrank k E=2 := FiniteField.finrank_extension k p 2
  have size : Fintype.card E=(Fintype.card k)^2 := by rw [Module.card_eq_pow_finrank (K:=k) (V:=E),deg]
  have over (j : Fin 4) : c j∈Set.range (algebraMap E K) := by
    apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
    rw [size,pow_two,pow_mul]
    exact congrFun fixed j
  choose entries lift using over
  let P := chartQuotient e c
  let Q := chartQuotient e c'
  have pk : P.ker=U := SetLike.coe_injective ((chartQuotient_kernel ..).trans first.symm)
  have qk : Q.ker=W := SetLike.coe_injective ((chartQuotient_kernel ..).trans second.symm)
  let J := ((chartQuotient e entries).restrictScalars k).comp (scalarExtension (L:=E) 4)
  have reads (x : Vec k 4) : P (extendVec ι x)=extendVec φ.toRingHom (J x) ∧
      Q (extendVec ι x)=extendVec φ.toRingHom (hermitianConj k E ∘ J x) := by
    have cs : extendVec φ.toRingHom entries=c := funext lift
    have xs : extendVec φ.toRingHom (extendVec (algebraMap k E) x)=extendVec ι x := funext fun i ↦ φ.commutes _
    have pv := chartQuotient_map φ.toRingHom e entries (extendVec (algebraMap k E) x)
    rw [cs,xs] at pv
    refine ⟨pv,?_⟩
    have conj := chartQuotient_map σ.toRingHom e c (extendVec ι x)
    have fixx : extendVec σ.toRingHom (extendVec ι x)=extendVec ι x := funext fun i ↦ σ.commutes _
    rw [fixx,show chartQuotient e c (extendVec ι x)=_ from pv] at conj
    apply conj.trans
    funext i
    change (φ (J x i))^Fintype.card k=φ ((J x i)^Fintype.card k)
    exact (φ.map_pow ..).symm
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun x zero ↦ by
    have l : extendVec ι x∈P.ker := (reads x).1.trans (by rw [zero];funext i;exact φ.map_zero)
    have r : extendVec ι x∈Q.ker := (reads x).2.trans (by rw [zero];funext i;exact (φ.toRingHom.comp (hermitianConj k E)).map_zero)
    have van := segreFactor_jointKernel S (show extendVec ι x∈U from pk ▸ l) (show extendVec ι x∈W from qk ▸ r)
    exact funext fun i ↦ (map_eq_zero ι).mp (congrFun van i)
  have ranks : finrank k (Vec k 4)=finrank k (Vec E 2) := by
    rw [←finrank_mul_finrank k E (Vec E 2),finrank_fin_fun,finrank_fin_fun,deg]
  let T := LinearEquiv.ofBijective J ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ranks).mp inj⟩
  exact ⟨E,inferInstance,inferInstance,inferInstance,φ,deg,T,P,Q,pk,qk,reads⟩

end DimensionGrowth
