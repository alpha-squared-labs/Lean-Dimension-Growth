/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveMarkedTwists
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry

/-! The five joint supports of the nine-variable conic. At top degree the ordinary base
costs three conditions and the frequency fibre costs four. At the special level the
costs are four and three. Fibre-dimension strata make both cuts constructible. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.PlaneConicFive
variable {K : Type} [Field K] [IsAlgClosed K]

private def cutLayer (L : Set (Vec K (9+9))) (V : Set (Vec K 9)) (t : ℕ) :=
  L ∩ (front (n:=9) ⁻¹' (V ∩ (largeFibreLocus (m:=9) (n:=9) L t)ᶜ))

omit [IsAlgClosed K] in
private theorem cutMem {L : Set (Vec K (9+9))} {V : Set (Vec K 9)} {t : ℕ} {z w : Vec K 9}
    (live : Fin.append z w∈L) (base : z∈V) (small : dimAtMost {u | Fin.append z u∈L} t) :
    Fin.append z w∈cutLayer L V t := by
  refine ⟨live,?_⟩
  change front (Fin.append z w)∈V ∧ front (Fin.append z w)∉largeFibreLocus L t
  rw [show front (Fin.append z w)=z from funext (Fin.append_left z w)]
  exact ⟨base,fun h ↦ h small⟩

private theorem cutBound (b c t : ℕ) : ∃ d,∀ (K : Type) [Field K] [IsAlgClosed K]
    (L : Set (Vec K (9+9))) (V : Set (Vec K 9)),complexity L b → complexity V c →
    complexity (cutLayer L V t) d ∧ ∀ j≤9,t≤9 → codimAtLeast V j → codimAtLeast (cutLayer L V t) (j+(9-t)) := by
  obtain ⟨a,size⟩ := largeFibreLocus_complexity 9 9 b t
  obtain ⟨a',comp⟩ := constructibleComplement_bound 9 a
  let l := 18+(c+a'+c*a')
  refine ⟨b+l+b*l,?_⟩
  intro K _ _ L V cl cv
  let J := LinearMap.funLeft K K (Fin.castAdd 9 : Fin 9 → Fin (9+9))
  let V' := V∩(largeFibreLocus (m:=9) (n:=9) L t)ᶜ
  have c' := cv.inter (comp K _ (size K L cl))
  have angular : complexity (cutLayer L V t) (b+l+b*l) := cl.inter (complexity_linearPullback J c')
  refine ⟨angular,?_⟩
  intro j hj ht base
  have slices (z : Vec K 9) : dimAtMost {u | Fin.append z u∈cutLayer L V t} t := by
    by_cases inZ : z∈V'
    · have dim := Classical.not_not.mp (show ¬¬dimAtMost {u | Fin.append z u∈L} t from inZ.2)
      exact dimAtMost_subset (fun u hu ↦ hu.1) dim
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      apply inZ
      have eq : front (Fin.append z u)=z := funext (Fin.append_left z u)
      exact eq ▸ hu.2
  have small := incidence_dimension_over_head (m:=9) (n:=9) (a:=9-j) (d:=t) _ angular V
    (segreDim_of_codim base) (fun q h ↦ h.2.1) slices
  refine Or.inr ⟨by omega,?_⟩
  simpa only [show 9-j+t=(9+9)-(j+(9-t)) by omega] using affineDim_le_of_dimAtMost small

def conicRow : Fin 5 → ℝ × ℕ := ![(9/2,0),(5,2),(5,3),(11/2,5),(6,7)]

private def markedLayers {k : Type} [Field k] [Fintype k] (H : EtaleData) (A : Mat (Alg k) 3) (G : Poly (Alg k) 4)
    (ψ : AddChar k ℂ) (V W : Set (Vec (Alg k) 9)) : Fin 5 → Set (Vec (Alg k) (9+9)) :=
  let L := stalkLayer H A G ψ
  ![Set.univ,cutLayer (L 2 4) Set.univ 7,front (n:=9) ⁻¹' V,cutLayer (L 3 5) V 7,
    cutLayer (L 3 6) V 5 ∪ cutLayer (L 3 6) W 6]

private theorem universe_size (n : ℕ) (K : Type) [Field K] : complexity (Set.univ : Set (Vec K n)) (n+1) := by
  let T : Chart K n := ⟨[],[]⟩
  exact ⟨by omega,[T],by simp,by simp [T,Chart.bounded],by simp [T,Chart.carrier]⟩

private theorem layers_bounded (b c : ℕ) : ∃ d,∀ (k : Type) [Field k] [Fintype k]
    (H : EtaleData) (A : Mat (Alg k) 3) (G : Poly (Alg k) 4) (ψ : AddChar k ℂ)
    (V W : Set (Vec (Alg k) 9)),complexity V c → complexity W c → codimAtLeast V 3 → codimAtLeast W 4 →
    (∀ e i,complexity (stalkLayer H A G ψ e i) b) →
    ∀ a,complexity (markedLayers H A G ψ V W a) d ∧ codimAtLeast (markedLayers H A G ψ V W a) (conicRow a).2 := by
  obtain ⟨d₁,r₁⟩ := cutBound b 10 7
  obtain ⟨d₃,r₃⟩ := cutBound b c 7
  obtain ⟨d₄,r₄⟩ := cutBound b c 5
  obtain ⟨d₅,r₅⟩ := cutBound b c 6
  refine ⟨19+d₁+(18+c)+d₃+(d₄+d₅),?_⟩
  intro k _ _ H A G ψ V W cv cw dv dw layer a
  let L := stalkLayer H A G ψ
  let J := LinearMap.funLeft (Alg k) (Alg k) (Fin.castAdd 9 : Fin 9 → Fin (9+9))
  have univ (n : ℕ) : codimAtLeast (Set.univ : Set (Vec (Alg k) n)) 0 :=
    Or.inr ⟨by omega,by simp [affineDim_univ]⟩
  have one := r₁ (Alg k) (L 2 4) Set.univ (layer ..) (universe_size _ _)
  have three := r₃ (Alg k) (L 3 5) V (layer ..) cv
  have ord := r₄ (Alg k) (L 3 6) V (layer ..) cv
  have spec := r₅ (Alg k) (L 3 6) W (layer ..) cw
  fin_cases a
  · exact ⟨(universe_size 18 _).enlarge (by omega),univ 18⟩
  · exact ⟨one.1.enlarge (by omega),one.2 0 (by decide) (by decide) (univ 9)⟩
  · exact ⟨(complexity_linearPullback J cv).enlarge (by omega),codimAtLeast_surjectivePreimage J
      (LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castAdd_injective 9 9)) dv⟩
  · exact ⟨three.1.enlarge (by omega),three.2 3 (by decide) (by decide) dv⟩
  · exact ⟨(complexity_union_add ord.1 spec.1).enlarge (by omega),codimAtLeast_union
      (ord.2 3 (by decide) (by decide) dv) (spec.2 4 (by decide) (by decide) dw)⟩

end DimensionGrowth.PlaneConicFive
