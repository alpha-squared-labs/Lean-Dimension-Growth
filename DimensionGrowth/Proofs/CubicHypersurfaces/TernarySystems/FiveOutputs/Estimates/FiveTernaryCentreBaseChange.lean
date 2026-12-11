/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum

/-! The invertible-centre condition is independent of the generator of
the projection kernel and is detected on any field of definition of
the five quadratic forms. Six rational input values span the entire
coefficient space, even over a finite field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem ternarySquare_extend {k E : Type} [Field k] [Field E] (φ : k →+* E) (x : Vec k 3) :
    sixTernarySquare (extendVec φ x)=extendVec φ (sixTernarySquare x) := by
  funext i
  fin_cases i <;> simp [sixTernarySquare,extendVec]

private theorem ternarySquare_grid_ext {k E : Type} [Field k] [Field E] (φ : k →+* E)
    (L J : Vec E 6 →ₗ[E] Vec E 5)
    (eq : ∀ x : Vec k 3,L (sixTernarySquare (extendVec φ x))=J (sixTernarySquare (extendVec φ x))) : L=J := by
  let Q := fun a b c:E ↦ sixTernarySquare ![a,b,c]
  have read (a b c : k) : L (Q (φ a) (φ b) (φ c))=J (Q (φ a) (φ b) (φ c)) := by
    have mapped : extendVec φ ![a,b,c]=![φ a,φ b,φ c] := by funext i;fin_cases i <;> rfl
    simpa only [mapped,Q] using eq ![a,b,c]
  have e₀ := read 1 0 0
  have e₁ := read 0 1 0
  have e₂ := read 0 0 1
  have e₀₁ := read 1 1 0
  have e₀₂ := read 1 0 1
  have e₁₂ := read 0 1 1
  simp only [map_zero,map_one] at e₀ e₁ e₂ e₀₁ e₀₂ e₁₂
  apply LinearMap.ext
  intro y
  have decomp : y=(y 0-y 1-y 2) • Q 1 0 0+y 1 • Q 1 1 0+y 2 • Q 1 0 1+
      (y 3-y 1-y 4) • Q 0 1 0+y 4 • Q 0 1 1+(y 5-y 2-y 4) • Q 0 0 1 := by
    funext i
    fin_cases i <;> simp [Q,sixTernarySquare] <;> ring
  calc
    L y=L ((y 0-y 1-y 2) • Q 1 0 0+y 1 • Q 1 1 0+y 2 • Q 1 0 1+
        (y 3-y 1-y 4) • Q 0 1 0+y 4 • Q 0 1 1+(y 5-y 2-y 4) • Q 0 0 1) := congrArg L decomp
    _=J ((y 0-y 1-y 2) • Q 1 0 0+y 1 • Q 1 1 0+y 2 • Q 1 0 1+
        (y 3-y 1-y 4) • Q 0 1 0+y 4 • Q 0 1 1+(y 5-y 2-y 4) • Q 0 0 1) := by
      simp only [map_add,map_smul,e₀,e₁,e₂,e₀₁,e₀₂,e₁₂]
    _=J y := congrArg J decomp.symm

private theorem rank_eq_of_span {k : Type} [Field k] {u v : Vec k 6} (nu : u≠0) (inside : u∈k ∙ v) :
    (sixTernarySymmetric u).rank=(sixTernarySymmetric v).rank := by
  obtain ⟨s,h⟩ := Submodule.mem_span_singleton.mp inside
  have ns : s≠0 := fun z ↦ nu (h.symm.trans (by rw [z,zero_smul]))
  rw [←h,map_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ns)]

private theorem ternaryFullRankCentre_iff {k : Type} [Field k] (M : NormalForms k 3 5)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (sur : Function.Surjective L) (nz : c≠0)
    (ker : L.ker=k ∙ c) (val : ∀ x,L (sixTernarySquare x)=M.mapValue x) :
    ternaryFullRankCentre M ↔ (sixTernarySymmetric c).rank=3 := by
  refine ⟨?_,fun rank ↦ ⟨L,c,sur,ker,val,rank⟩⟩
  rintro ⟨J,d,_,jk,jv,dr⟩
  have same : L=J := ternarySquare_grid_ext (RingHom.id k) L J (fun x ↦ (val _).trans (jv _).symm)
  have mem : c∈k ∙ d := jk ▸ (same ▸ (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c))
  exact (rank_eq_of_span nz mem).trans dr

/-- The rank-three centre of a system over the geometric closure
descends with its five rational quadratic polynomials. -/
theorem fiveTernary_fullRankCentre_baseChange {k : Type} [Field k] (H : NormalForms k 3 5)
    (M : NormalForms (Alg k) 3 5) (defn : ∀ i,M.outputs i=geometric (H.outputs i)) :
    ternaryFullRankCentre H ↔ ternaryFullRankCentre M := by
  let φ := algebraMap k (Alg k)
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre H
  obtain ⟨J,d,sur,nd,jker,read⟩ := fiveTernary_projectionCentre M
  rw [ternaryFullRankCentre_iff H L c onto nc ker values,ternaryFullRankCentre_iff M J d sur nd jker read]
  let U := (L.toMatrix'.map φ).mulVecLin
  have eqU : U=J := by
    apply ternarySquare_grid_ext φ
    intro x
    rw [read,ternarySquare_extend,show U (extendVec φ (sixTernarySquare x))=_ from geometricQuotient_extendVec L _,values]
    funext j
    change φ (eval x (H.outputs j))=eval _ (M.outputs j)
    rw [defn];exact MvPolynomial.map_eval φ x _
  let c' := extendVec φ c
  have nz : c'≠0 := by
    intro z
    apply nc
    exact funext (fun i ↦ (map_eq_zero φ).mp (congrFun z i))
  have inside : c'∈(Alg k) ∙ d := by
    rw [←jker,LinearMap.mem_ker,←eqU]
    have mc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
    rw [show U c'=_ from geometricQuotient_extendVec L c,mc]
    ext i;simp [extendVec]
  rw [←rank_eq_of_span nz inside]
  have mat : sixTernarySymmetric c'=(sixTernarySymmetric c).map φ := rfl
  have unit : (sixTernarySymmetric c').det=0 ↔ (sixTernarySymmetric c).det=0 := by
    rw [mat,show ((sixTernarySymmetric c).map φ).det=φ (sixTernarySymmetric c).det from (φ.map_det _).symm,map_eq_zero]
  have smaller := (determinantSplit_singularRank (sixTernarySymmetric c')).symm.trans
    (unit.trans (determinantSplit_singularRank (sixTernarySymmetric c)))
  have r₁ : (sixTernarySymmetric c).rank≤3 := (sixTernarySymmetric c).rank_le_card_width
  have r₂ : (sixTernarySymmetric c').rank≤3 := (sixTernarySymmetric c').rank_le_card_width
  omega

end DimensionGrowth
