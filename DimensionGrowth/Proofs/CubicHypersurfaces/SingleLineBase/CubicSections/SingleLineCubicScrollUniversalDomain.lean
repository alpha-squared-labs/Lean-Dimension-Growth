/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalQuadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalQuadrics
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineGeometricFrameTwists
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The universal incidence for the original two-endpoint transform. Both
the quadrics and the mask frame vary. Point separation holds on every
parameter fibre, including singular or dependent choices of matrices. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Universal

private def raw {k : Type} [Field k] (O : Set (Vec k 8)) (z : Vec k baseCount) : Set (Vec k 6) :=
  {q | scalars q≠0 ∧ value false z q≠0 ∧ value true z q≠0 ∧ relation z q=0 ∧
    maskRead false z q∈O ∧ maskRead true z q∈O}

private def template {k : Type} [Field k] (O : Set (Vec (Alg k) 8)) : Twists k baseCount 6 8 where
  domain := raw O
  phase := 0
  outputs i := map (Int.castRingHom k) (frequency symbolicBase symbolicPoint i)

private theorem template_D {k : Type} [Field k] (O : Set (Vec (Alg k) 8)) (z : Vec (Alg k) baseCount) (q : Vec (Alg k) 6) :
    (template O).D z q=frequency z q := by
  funext i
  change eval (Fin.append z q) (map (algebraMap k (Alg k)) (map _ _))=_
  rw [MvPolynomial.map_map,show (algebraMap k (Alg k)).comp (Int.castRingHom k)=Int.castRingHom (Alg k) from Subsingleton.elim _ _]
  exact (specialize z q).2.2.1 i

private theorem template_finite {k : Type} [Field k] (O : Set (Vec (Alg k) 8)) : (template O).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  intro x hx y hy
  obtain ⟨hx,ex⟩ := hx;obtain ⟨hy,ey⟩ := hy
  have eq : frequency z x=frequency z y := (template_D O z x).symm.trans (ex.trans (ey.symm.trans (template_D O z y)))
  let X := front (m:=4) (n:=2) x
  let Y := front (m:=4) (n:=2) y
  have head : X=Y := funext fun i ↦ by simpa only [frequency,Fin.append_right] using congrFun eq (i.natAdd 4)
  have read (s : Bool) : value s z x=value s z y := by
    change quadraticRead _ (X+_)=quadraticRead _ (Y+_);rw [head]
  have tail : back (m:=4) (n:=2) x 1=back (m:=4) (n:=2) y 1 := by
    apply smul_left_injective (Alg k) hy.2.2.1
    rw [←read true]
    funext i
    simpa only [frequency,Fin.append_left,read] using congrFun eq (i.castAdd 4)
  have sum := hx.2.2.2.1.trans hy.2.2.2.1.symm
  change _+_+freq z=_+_+freq z at sum
  rw [read false,read true,tail] at sum
  have first := smul_left_injective (Alg k) hy.2.1 (add_right_cancel (add_right_cancel sum))
  have same : back (m:=4) (n:=2) x=back (m:=4) (n:=2) y := funext fun i ↦ by fin_cases i <;> assumption
  exact Fin.append_castAdd_natAdd.symm.trans ((congrArg₂ Fin.append head same).trans Fin.append_castAdd_natAdd)

private def integerRead {k : Type} [Field k] {n m : ℕ} (P : Fin m → Poly ℤ n) (x : Vec k n) : Vec k m :=
  fun i ↦ eval x (map (Int.castRingHom k) (P i))

private def bound {n m : ℕ} (P : Fin m → Poly ℤ n) := Finset.univ.sup fun i ↦ (P i).totalDegree

private theorem integers_degree {k : Type} [Field k] {n m : ℕ} (P : Fin m → Poly ℤ n) (i : Fin m) :
    (map (Int.castRingHom k) (P i)).totalDegree≤bound P :=
  (Finset.sup_mono (support_map_subset _ _)).trans (Finset.le_sup (f:=fun i ↦ (P i).totalDegree) (Finset.mem_univ i))

private theorem zeros_size {n m : ℕ} (P : Fin m → Poly ℤ n) :
    ∃ B,∀ (k : Type) [Field k],complexity {x : Vec k n | integerRead P x=0} B := by
  refine ⟨n+(m+bound P)+1,?_⟩
  intro k _
  let A : Chart k n := ⟨List.ofFn (fun i ↦ map (Int.castRingHom k) (P i)),[]⟩
  have size : A.bounded (m+bound P) := by
    refine ⟨by simp [A],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ : ∃ i,map (Int.castRingHom k) (P i)=f := by simpa [A] using hf
    exact (integers_degree P i).trans (Nat.le_add_left ..)
  have eq : {x : Vec k n | integerRead P x=0}=A.carrier := by
    ext x;simp [A,Chart.carrier,funext_iff,integerRead]
  exact eq ▸ Chart.complexity_carrier size

private theorem nonzeros_size {n m : ℕ} (P : Fin m → Poly ℤ n) :
    ∃ B,∀ (k : Type) [Field k],complexity {x : Vec k n | integerRead P x≠0} B := by
  obtain ⟨d,size⟩ := zeros_size P
  obtain ⟨b,comp⟩ := constructibleComplement_bound n d
  exact ⟨b,fun k _ ↦ comp k _ (size k)⟩

private theorem template_complex (a : ℕ) : ∃ b,∀ (k : Type) [Field k] (O : Set (Vec k 8)),complexity O a →
    complexity (joint (raw O)) b := by
  let scalar : Fin 1 → Poly ℤ arity := fun _ ↦ scalars symbolicPoint
  let L (s) := value s symbolicBase symbolicPoint
  let A := relation symbolicBase symbolicPoint
  let F (s) := maskRead s symbolicBase symbolicPoint
  obtain ⟨ds,cs⟩ := nonzeros_size scalar
  obtain ⟨dl,cl⟩ := nonzeros_size (L false)
  obtain ⟨dr,cr⟩ := nonzeros_size (L true)
  obtain ⟨da,ca⟩ := zeros_size A
  let meet (u v : ℕ) := u+v+u*v
  let maskBound (s : Bool) := arity+a+a*bound (F s)
  refine ⟨meet ds (meet dl (meet dr (meet da (meet (maskBound false) (maskBound true))))),?_⟩
  intro k _ O co
  have mask (s : Bool) : complexity ((integerRead (F s)) ⁻¹' O) (maskBound s) :=
    topTwistChart_preimageComplexity _ (integers_degree (F s)) co
  have eq : joint (raw O)={x : Vec k arity | integerRead scalar x≠0} ∩
      ({x | integerRead (L false) x≠0} ∩ ({x | integerRead (L true) x≠0} ∩
      ({x | integerRead A x=0} ∩ ((integerRead (F false)) ⁻¹' O ∩ (integerRead (F true)) ⁻¹' O)))) := by
    ext x
    let z := front (m:=baseCount) (n:=6) x
    let q := back (m:=baseCount) (n:=6) x
    have h := specialize z q
    have app : Fin.append z q=x := Fin.append_castAdd_natAdd
    simp only [app,Function.comp_apply] at h
    have readS : integerRead scalar x=0 ↔ scalars q=0 := by
      constructor
      · intro zero;exact h.2.2.2.2.symm.trans (congrFun zero 0)
      · intro zero;exact funext fun _ ↦ h.2.2.2.2.trans zero
    have readL (s) : integerRead (L s) x=value s z q := funext (h.1 s)
    have readA : integerRead A x=relation z q := funext h.2.2.2.1
    have readF (s) : integerRead (F s) x=maskRead s z q := funext (h.2.1 s)
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,readL,readA,readF]
    exact and_congr (not_congr readS.symm) Iff.rfl
  rw [eq];exact (cs k).inter ((cl k).inter ((cr k).inter ((ca k).inter ((mask false).inter (mask true)))))

private theorem template_size (a : ℕ) : ∃ b,∀ (k : Type) [Field k] (E : Endpoint k 8 4 4),
    complexity E.openSet a → (template E.openSet).size b := by
  let F := frequency symbolicBase symbolicPoint
  obtain ⟨c,cs⟩ := template_complex a
  obtain ⟨b,size⟩ := polynomialTwists_size baseCount 6 8 c (bound F)
  refine ⟨b,fun k _ E cx ↦ size k _ rfl (cs _ _ cx) (by simp [template]) (integers_degree F) ?_⟩
  intro σ z q
  let g := σ.toRingHom
  have h := natural g z q
  have readVal (s : Bool) : value s (extendVec g z) (extendVec g q)=extendVec g (value s z q) :=
    funext fun i ↦ (h.1 s i).symm
  have readMask (s : Bool) : maskRead s (extendVec g z) (extendVec g q)=extendVec g (maskRead s z q) :=
    funext fun i ↦ (h.2.1 s i).symm
  have readRel : relation (extendVec g z) (extendVec g q)=extendVec g (relation z q) :=
    funext fun i ↦ (h.2.2.2.1 i).symm
  have ne {d : ℕ} (x : Vec (Alg k) d) : extendVec g x=0 ↔ x=0 := by
    simp [funext_iff,extendVec,g]
  let Z := extendVec g z
  let Q := extendVec g q
  have sc : scalars Q=g (scalars q) := h.2.2.2.2.symm
  change (scalars Q≠0 ∧ value false Z Q≠0 ∧ value true Z Q≠0 ∧ relation Z Q=0 ∧
    maskRead false Z Q∈E.openSet ∧ maskRead true Z Q∈E.openSet) ↔ _
  have val (s : Bool) : value s Z Q≠0 ↔ value s z q≠0 := by rw [readVal];exact not_congr (ne _)
  have mk (s : Bool) : maskRead s Z Q∈E.openSet ↔ maskRead s z q∈E.openSet := by rw [readMask];exact E.descent σ _
  exact and_congr (sc ▸ not_congr σ.map_eq_zero_iff) (and_congr (val false) (and_congr (val true)
    (and_congr ((congrArg (·=0) readRel).to_iff.trans (ne _)) (and_congr (mk false) (mk true)))))

end DimensionGrowth.SingleLineCubicScroll.Universal
