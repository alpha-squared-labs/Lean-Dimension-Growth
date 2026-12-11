/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryAxisTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Geometric supports for the axial trace in the sixteen joined model
coordinates. The two possible normalizations of the binary direction use
four base parameters. When D=B=0, six more parameters suffice for all
eight twisting coordinates. Both parametrizations are polynomial. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private def axisDirection {R : Type} [CommRing R] (swap : Bool) (u h : R) : Vec R 3 :=
  if swap then ![u,1,h] else ![1,u,h]

private def axisJoined {R : Type} [CommRing R] (swap : Bool) (y : Vec R 4) (w : Vec R 8) : Vec R 16 :=
  Fin.append (Fin.append (squareAxis (y 0)) (fun i ↦ y 1*ternarySquareCentreMap (axisDirection swap (y 2) (y 3)) i)) w

private def freeTwists {R : Type} [CommRing R] (swap : Bool) (κ : R) (y : Vec R 4) (z : Vec R 6) : Vec R 8 :=
  let a := y 0
  let μ := y 1
  let u := y 2
  let h := y 3
  let l₂ := μ*z 5
  let c₀ := -a*z 5-(z 0*u+z 1*u^2+z 2*h+z 3*h*u)
  let l₀ := μ*κ*h^3-z 4*u-l₂*h
  if swap then Fin.append (![z 1,z 0,c₀,z 3,z 2] : Vec R 5) (![z 4,l₀,l₂] : Vec R 3)
  else Fin.append (![c₀,z 0,z 1,z 2,z 3] : Vec R 5) (![l₀,z 4,l₂] : Vec R 3)

private def axisAllMap {R : Type} [CommRing R] (swap : Bool) (x : Vec R (4+8)) := axisJoined swap (front x) (back x)
private def axisTopMap {R : Type} [CommRing R] (swap : Bool) (κ : R) (x : Vec R (4+6)) :=
  axisJoined swap (front x) (freeTwists swap κ (front x) (back x))

private theorem axisJoined_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (swap : Bool)
    (y : Vec R 4) (w : Vec R 8) : φ ∘ axisJoined swap y w=axisJoined swap (φ ∘ y) (φ ∘ w) := by
  funext i
  change Fin (8+8) at i
  cases i using Fin.addCases with
  | right i => simp only [Function.comp_apply,axisJoined,Fin.append_right]
  | left i =>
    simp only [Function.comp_apply,axisJoined,Fin.append_left]
    change Fin (3+5) at i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left];fin_cases i <;> simp [squareAxis]
    | right i => simp only [Fin.append_right];fin_cases i <;> cases swap <;> simp [axisDirection,ternarySquareCentreMap]

private theorem freeTwists_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (swap : Bool)
    (κ : R) (y : Vec R 4) (z : Vec R 6) : φ ∘ freeTwists swap κ y z=freeTwists swap (φ κ) (φ ∘ y) (φ ∘ z) := by
  funext i
  change Fin (5+3) at i
  cases swap <;> cases i using Fin.addCases with
  | left i => simp only [Function.comp_apply,freeTwists,Bool.false_eq_true,↓reduceIte,Fin.append_left];fin_cases i <;> simp
  | right i => simp only [Function.comp_apply,freeTwists,Bool.false_eq_true,↓reduceIte,Fin.append_right];fin_cases i <;> simp

private theorem axisTopMap_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (swap : Bool)
    (κ : R) (x : Vec R 10) : φ ∘ axisTopMap swap κ x=axisTopMap swap (φ κ) (φ ∘ x) := by
  rw [axisTopMap,axisJoined_map,freeTwists_map];rfl

private def axisSpec {k : Type} [Field k] (κ : k) : Polynomial ℤ →+* k := Polynomial.eval₂RingHom (Int.castRingHom k) κ

private def axisImage {k : Type} [Field k] {d : ℕ} (κ : k) (P : Fin 16 → Poly (Polynomial ℤ) d) : Set (Vec k 16) :=
  parametrizedImage (a:=0) (Set.univ : Set (Vec k d)) (fun i ↦ map (axisSpec κ) (P i))

private theorem axisImage_bounds {d : ℕ} (P : Bool → Fin 16 → Poly (Polynomial ℤ) d) :
    ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (κ : k) (swap : Bool),
      complexity (axisImage κ (P swap)) b ∧ affineDim (axisImage κ (P swap))≤(d:ℕ) := by
  let deg := Finset.univ.sup (fun j : Bool×Fin 16 ↦ (P j.1 j.2).totalDegree)
  obtain ⟨B,images⟩ := parametrizedImage_complexity d 0 16 (d+1) deg
  refine ⟨B,?_⟩
  intro k _ _ κ swap
  let whole : Chart k d := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec k d)) (d+1) :=
    ⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨images k Set.univ _ cx (fun i ↦ ?_), (parametrizedImage_dimension Set.univ _).trans (by simp [affineDim_univ])⟩
  unfold totalDegree
  exact (Finset.sup_mono (support_map_subset (axisSpec κ) (P swap i))).trans
    (Finset.le_sup (f:=fun j : Bool×Fin 16 ↦ (P j.1 j.2).totalDegree) (Finset.mem_univ (swap,i)))

private theorem axisImage_mem {k : Type} [Field k] {d : ℕ} (κ : k) (P : Fin 16 → Poly (Polynomial ℤ) d)
    (x : Vec k d) : ((eval x).comp (map (axisSpec κ))) ∘ P ∈ axisImage κ P := by
  refine ⟨x,Set.mem_univ _,0,?_⟩
  have noFree : Fin.append x (0:Vec k 0)=x := funext fun i ↦ Fin.append_left ..
  simp only [noFree,Function.comp_def,RingHom.comp_apply]

private def axisAllPoly (swap : Bool) : Fin 16 → Poly (Polynomial ℤ) 12 := axisAllMap swap X
private def axisTopPoly (swap : Bool) : Fin 16 → Poly (Polynomial ℤ) 10 := axisTopMap swap (C Polynomial.X) X

private theorem all_mem {k : Type} [Field k] (κ : k) (swap : Bool) (y : Vec k 4) (w : Vec k 8) :
    axisJoined swap y w∈axisImage κ (axisAllPoly swap) := by
  let x := Fin.append y w
  let φ := (eval x).comp (map (axisSpec κ))
  have var : φ ∘ (X : Fin 12 → Poly (Polynomial ℤ) 12)=x := funext fun i ↦ by simp [φ]
  have natural : φ ∘ axisAllPoly swap=axisAllMap swap x := by
    have h := axisJoined_map φ swap (front (n:=8) (X : Fin 12 → Poly (Polynomial ℤ) 12)) (back X)
    change _=axisJoined swap (front x) (back x)
    rw [←var]
    exact h
  have joined : axisAllMap swap x=axisJoined swap y w := by
    simp only [axisAllMap,x,show front (Fin.append y w)=y from funext (Fin.append_left y w),
      show back (Fin.append y w)=w from funext (Fin.append_right y w)]
  exact natural.trans joined ▸ axisImage_mem κ (axisAllPoly swap) x

private theorem top_mem {k : Type} [Field k] (κ : k) (swap : Bool) (y : Vec k 4) (z : Vec k 6) :
    axisJoined swap y (freeTwists swap κ y z)∈axisImage κ (axisTopPoly swap) := by
  let x := Fin.append y z
  let φ := (eval x).comp (map (axisSpec κ))
  have v : φ ∘ (X : Fin 10 → Poly (Polynomial ℤ) 10)=x := funext fun i ↦ by simp [φ]
  have c : φ (C Polynomial.X)=κ := by simp [φ,axisSpec]
  have h := axisTopMap_map φ swap (C Polynomial.X) (X : Fin 10 → Poly (Polynomial ℤ) 10)
  rw [v,c] at h
  have joined : axisTopMap swap κ x=axisJoined swap y (freeTwists swap κ y z) := by
    simp only [axisTopMap,x,show front (Fin.append y z)=y from funext (Fin.append_left y z),
      show back (Fin.append y z)=z from funext (Fin.append_right y z)]
  exact h.trans joined ▸ axisImage_mem κ (axisTopPoly swap) x

private theorem axis_solve {k : Type} [Field k] (swap : Bool) (a μ u h κ : k) (nm : μ≠0)
    (c : Vec k 5) (l : Vec k 3) (D : squareAxisCoefficients (axisDirection swap u h) a μ κ c l 0=0)
    (B : squareAxisCoefficients (axisDirection swap u h) a μ κ c l 1=0) :
    ∃ z : Vec k 6,freeTwists swap κ ![a,μ,u,h] z=Fin.append c l := by
  cases swap
  · refine ⟨![c 1,c 2,c 3,c 4,l 1,l 2/μ],?_⟩
    simp [squareAxisCoefficients,axisDirection,ternarySquareCentreMap,dot,Fin.sum_univ_succ] at D B
    simp only [freeTwists,Bool.false_eq_true,↓reduceIte]
    apply congrArg₂ Fin.append
    · funext i;fin_cases i <;> simp
      field_simp;linear_combination B
    · funext i;fin_cases i <;> simp [mul_div_cancel₀ _ nm];linear_combination -D
  · refine ⟨![c 1,c 0,c 4,c 3,l 0,l 2/μ],?_⟩
    simp [squareAxisCoefficients,axisDirection,ternarySquareCentreMap,dot,Fin.sum_univ_succ] at D B
    simp only [freeTwists,↓reduceIte]
    apply congrArg₂ Fin.append
    · funext i;fin_cases i <;> simp
      field_simp;linear_combination B
    · funext i;fin_cases i <;> simp [mul_div_cancel₀ _ nm];linear_combination -D

/-- Character-independent geometric supports on the joined model coordinates
(p,v,c,l). Their codimensions are four for any nonempty axial fibre and
six when both D and B vanish. The same bound holds at the zero shift. -/
theorem fiveTernary_axis_support : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (κ : k),
    ∃ V W : Set (Vec k 16),complexity V b ∧ codimAtLeast V 4 ∧ complexity W b ∧ codimAtLeast W 6 ∧
      ∀ (U : Vec k 3) (a μ : k) (c : Vec k 5) (l : Vec k 3), (U 0=1 ∨ U 1=1) → μ≠0 →
        let x := Fin.append (Fin.append (squareAxis a) (μ • ternarySquareCentreMap U)) (Fin.append c l)
        let A := squareAxisCoefficients U a μ κ c l
        x∈V ∧ (A 0=0 → A 1=0 → x∈W) := by
  obtain ⟨b,mid⟩ := axisImage_bounds axisAllPoly
  obtain ⟨d,top⟩ := axisImage_bounds axisTopPoly
  refine ⟨(2*b+16)+(2*d+16),?_⟩
  intro k _ _ κ
  let V := axisImage κ (axisAllPoly false) ∪ axisImage κ (axisAllPoly true)
  let W := axisImage κ (axisTopPoly false) ∪ axisImage κ (axisTopPoly true)
  have vd := dimAtMost_union (dimAtMost_of_affineDim_le _ (mid k κ false).2) (dimAtMost_of_affineDim_le _ (mid k κ true).2)
  have wd := dimAtMost_union (dimAtMost_of_affineDim_le _ (top k κ false).2) (dimAtMost_of_affineDim_le _ (top k κ true).2)
  refine ⟨V,W,(complexity_union_add (mid k κ false).1 (mid k κ true).1).enlarge (by omega),
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=12) vd⟩,
    (complexity_union_add (top k κ false).1 (top k κ true).1).enlarge (by omega),
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) wd⟩,?_⟩
  intro U a μ c l unit nm
  obtain ⟨swap,u,h,dir⟩ : ∃ (swap : Bool) (u h : k),U=axisDirection swap u h := by
    rcases unit with x|x
    · exact ⟨false,U 1,U 2,funext fun i ↦ by fin_cases i <;> simp [axisDirection,x]⟩
    · exact ⟨true,U 0,U 2,funext fun i ↦ by fin_cases i <;> simp [axisDirection,x]⟩
  subst U
  let y : Vec k 4 := ![a,μ,u,h]
  change axisJoined swap y (Fin.append c l)∈V ∧ _
  constructor
  · have m := all_mem κ swap y (Fin.append c l)
    cases swap
    · exact Or.inl m
    · exact Or.inr m
  · intro D B
    obtain ⟨z,eq⟩ := axis_solve swap a μ u h κ nm c l D B
    have m := top_mem κ swap y z
    rw [show freeTwists swap κ y z=Fin.append c l from eq] at m
    cases swap
    · exact Or.inl m
    · exact Or.inr m

private theorem axis_extend_append {k E : Type} [Field k] [Field E] (φ : k →+* E) {m n : ℕ}
    (u : Vec k m) (v : Vec k n) : extendVec φ (Fin.append u v)=Fin.append (extendVec φ u) (extendVec φ v) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [extendVec,Fin.append_left]
  | right i => simp only [extendVec,Fin.append_right]

private theorem axis_extend_coeff {k E : Type} [Field k] [Field E] (φ : k →+* E) (U : Vec k 3) (a μ κ : k)
    (c : Vec k 5) (l : Vec k 3) (i : Fin 4) : φ (squareAxisCoefficients U a μ κ c l i)=
      squareAxisCoefficients (extendVec φ U) (φ a) (φ μ) (φ κ) (extendVec φ c) (extendVec φ l) i := by
  have three : φ (3:k)=(3:E) := map_ofNat φ 3
  fin_cases i <;> simp [squareAxisCoefficients,squareCentreMixedCoefficient,extendVec,dot,ternarySquareCentreMap,Fin.sum_univ_succ,three]

/-- The two geometric supports control the actual masked trace at every
axial parameter over every finite field of characteristic greater than
three. The supports are fixed before the additive character. -/
theorem fiveTernary_axis_traceStrata : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (κ : k),
    ∃ V W : Set (Vec (Alg k) 16),complexity V b ∧ codimAtLeast V 4 ∧ complexity W b ∧ codimAtLeast W 6 ∧
    ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ i,M.outputs i=geometric (H.outputs i)) →
    (∀ x,H.mapValue x=ternarySquareCentreMap x) → (∀ x,eval x H.residual=κ*(x 2)^3) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠3 → ∀ (a : k) (v c : Vec k 5) (l : Vec k 3),
      let x := Fin.append (Fin.append (squareAxis a) v) (Fin.append c l)
      let T := twoEndpointTrace H M ψ (Fin.append (squareAxis a) v) (Fin.append c l)
      let q := residueSize k
      (¬geomGrid V x → T=0) ∧ ‖T‖≤q^2 ∧ (¬geomGrid W x → ‖T‖≤q*(7+2*Real.sqrt q)) := by
  obtain ⟨b,support⟩ := fiveTernary_axis_support
  refine ⟨b,?_⟩
  intro k _ _ _ κ
  let φ := algebraMap k (Alg k)
  obtain ⟨V,W,cv,dv,cw,dw,cover⟩ := support (Alg k) (φ κ)
  refine ⟨V,W,cv,dv,cw,dw,?_⟩
  intro H M defn model res ψ nt p3 a v c l
  dsimp only
  let q := residueSize k
  have nonneg : 0≤q := Nat.cast_nonneg _
  rcases fiveTernary_axis_trace_or_output H M defn model a v (Fin.append c l) ψ with zero|⟨U,μ,pivot,nm,rfl⟩
  · rw [zero,norm_zero]
    exact ⟨fun _ ↦ rfl,sq_nonneg _,fun _ ↦ mul_nonneg nonneg (by positivity)⟩
  let X := Fin.append (Fin.append (squareAxis a) (μ • ternarySquareCentreMap U)) (Fin.append c l)
  let A := squareAxisCoefficients U a μ κ c l
  have pivot' : extendVec φ U 0=1 ∨ extendVec φ U 1=1 := pivot.elim
    (fun h ↦ Or.inl (by simp [extendVec,h])) (fun h ↦ Or.inr (by simp [extendVec,h]))
  have inside := cover (extendVec φ U) (φ a) (φ μ) (extendVec φ c) (extendVec φ l) pivot' ((map_ne_zero φ).mpr nm)
  have axis : extendVec φ (squareAxis a)=squareAxis (φ a) := funext fun i ↦ by fin_cases i <;> simp [extendVec,squareAxis]
  have freq : extendVec φ (μ • ternarySquareCentreMap U)=φ μ • ternarySquareCentreMap (extendVec φ U) :=
    funext fun i ↦ by fin_cases i <;> simp [extendVec,ternarySquareCentreMap]
  have geom : extendVec φ X=Fin.append (Fin.append (squareAxis (φ a)) (φ μ • ternarySquareCentreMap (extendVec φ U)))
      (Fin.append (extendVec φ c) (extendVec φ l)) := by simp only [X,axis_extend_append,axis,freq]
  have low : geomGrid V X := by
    change extendVec φ X∈V
    rw [geom]
    exact inside.1
  have high : A 0=0 → A 1=0 → geomGrid W X := by
    intro d bin
    change extendVec φ X∈W
    rw [geom]
    apply inside.2 <;> rw [←axis_extend_coeff]
    · exact (congrArg φ d).trans (map_zero _)
    · exact (congrArg φ bin).trans (map_zero _)
  have bound := fiveTernary_axis_traceBounds p3 H M defn model κ res U pivot a μ nm c l ψ nt
  refine ⟨fun out ↦ (out low).elim,bound.1,?_⟩
  intro outside
  by_cases non : A 3≠0
  · exact (bound.2.1 non).trans (mul_le_mul_of_nonneg_left (by linarith) nonneg)
  have active : A 0≠0 ∨ A 1≠0 ∨ A 2≠0 := by
    by_contra! vanish
    exact outside (high vanish.1 vanish.2.1)
  exact (bound.2.2 (not_not.mp non) active).trans (by nlinarith [mul_nonneg nonneg (Real.sqrt_nonneg q)])

end DimensionGrowth
