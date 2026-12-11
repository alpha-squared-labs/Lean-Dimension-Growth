/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryNonproportionalSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryAxisSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Over the actual residue field a nonzero binary coordinate recovers
both coordinates of the geometric ruling. Proportional outputs occupy a
single bounded subset of codimension four, with all eight twists free. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem fiveTernary_rationalRuledFrequency {k : Type} [Field k]
    (M : NormalForms (Alg k) 3 5) (model : ∀ x,M.mapValue x=ternarySquareCentreMap x)
    (p : Vec k 3) (v : Vec k 5) (active : p 0≠0 ∨ p 1≠0)
    (dim : 2≤affineDim (twoEndpointFiber M (extendVec (algebraMap k (Alg k)) p)
      (extendVec (algebraMap k (Alg k)) v))) : ∃ μ δ : k, v=squareCentreFrequency p μ δ := by
  let φ := algebraMap k (Alg k)
  have hu : extendVec φ p 0≠0 ∨ extendVec φ p 1≠0 := active.imp ((map_ne_zero φ).mpr) ((map_ne_zero φ).mpr)
  obtain ⟨a,b,eq⟩ := fiveTernary_squareCentre_alignment M model _ _ hu dim
  have read (r t : k) (nr : r≠0) {c : Alg k} (val : φ t=c*φ r) : φ (t/r)=c := by
    rw [map_div₀, val, mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr nr)]
  obtain ⟨μ,η,ma,eb⟩ : ∃ μ η : k, φ μ=a ∧ φ η=b := by
    rcases active with h|h
    · refine ⟨v 0/(p 0)^2,v 3/p 0,read _ _ (pow_ne_zero 2 h) ?_,read _ _ h (congrFun eq 3)⟩
      rw [map_pow]; exact congrFun eq 0
    · refine ⟨v 2/(p 1)^2,v 4/p 1,read _ _ (pow_ne_zero 2 h) ?_,read _ _ h (congrFun eq 4)⟩
      rw [map_pow]; exact congrFun eq 2
  refine ⟨μ,η-p 2*μ,funext fun i ↦ φ.injective ?_⟩
  have item := congrFun eq i
  fin_cases i <;> simpa [squareCentreFrequency,extendVec,ma,eb] using item

set_option maxHeartbeats 800000 in
theorem fiveTernary_proportionalBase_support :
    ∃ B,∀ (k : Type) [Field k] [IsAlgClosed k],
      complexity (Set.range (proportionalBaseMap (R:=k))) B ∧ codimAtLeast (Set.range (proportionalBaseMap (R:=k))) 4 := by
  let P := proportionalBaseMap (X : Vec (Poly ℤ 12) 12)
  let d := Finset.univ.sup fun j ↦ (P j).totalDegree
  obtain ⟨B,bounded⟩ := parametrizedImage_complexity 12 0 16 13 d
  refine ⟨B,?_⟩
  intro k _ _
  let ψ := Int.castRingHom k
  let Q (j : Fin 16) := map ψ (P j)
  have val (x : Vec k 12) (y : Vec k 0) : (fun j ↦ eval (Fin.append x y) (Q j))=proportionalBaseMap x := by
    let ρ := (eval (Fin.append x y)).comp (map ψ)
    funext j
    have empty : Fin.append x y=x := funext fun i ↦ Fin.append_left x y i
    simpa [ρ,P,Q,Function.comp_def,empty] using mapBase ρ (X : Vec (Poly ℤ 12) 12) j
  have eq : Set.range (proportionalBaseMap (R:=k))=parametrizedImage (a:=0) Set.univ Q := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,Set.mem_univ _,0,val x 0⟩
    · rintro ⟨x,_,y,rfl⟩
      exact ⟨x,(val x y).symm⟩
  rw [eq]
  let whole : Chart k 12 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec k 12)) 13 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨bounded k _ Q cx (fun j ↦ ?_),Or.inr ⟨by decide,(parametrizedImage_dimension (a:=0) (Set.univ : Set (Vec k 12)) Q).trans (by simp [affineDim_univ])⟩⟩
  change (map ψ (P j)).totalDegree≤d
  rw [totalDegree]
  exact (Finset.sup_mono (support_map_subset _ _)).trans (Finset.le_sup (f:=fun j ↦ (P j).totalDegree) (Finset.mem_univ j))

theorem fiveTernary_proportionalBase_mem {k E : Type} [Field k] [Field E] (φ : k →+* E)
    (p : Vec k 3) (μ : k) (w : Vec k 8) :
    extendVec φ (Fin.append (Fin.append p (squareCentreFrequency p μ 0)) w)∈Set.range (proportionalBaseMap (R:=E)) := by
  let y := Fin.append p ![μ]
  let z := Fin.append y w
  have result : proportionalBaseMap z=Fin.append (Fin.append p (squareCentreFrequency p μ 0)) w := by
    simp only [proportionalBaseMap,show front z=y from funext (Fin.append_left y w),
      show back z=w from funext (Fin.append_right y w),show front y=p from funext (Fin.append_left p ![μ]),
      show back (m:=3) (n:=1) y 0=μ from Fin.append_right p ![μ] 0]
    apply congrArg (fun v : Vec k 5 ↦ Fin.append (Fin.append p v) w)
    funext i
    fin_cases i <;> simp [squareCentreFrequency,ternarySquareCentreMap] <;> ring
  refine ⟨φ ∘ z,?_⟩
  rw [←result]
  exact funext fun j ↦ (mapBase φ z j).symm

end DimensionGrowth
