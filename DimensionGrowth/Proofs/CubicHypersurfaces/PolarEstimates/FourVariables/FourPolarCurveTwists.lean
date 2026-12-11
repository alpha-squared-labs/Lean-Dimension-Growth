/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds

/-! Apply `Claim.topDegreeTwists` to a fixed geometric mask with a polynomial map to the original
frequency dual. This gives actual finite-field character sums, including for
the coordinate difference map on pairs of points of a curve. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

private def fourPolarOutputTwists (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n) : Twists k 0 n m where
  domain _ := S
  phase := 0
  outputs i := rename (Fin.natAdd 0) (D i)

private theorem fourPolarOutputTwists_D (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n)
    (z : Vec (Alg k) 0) (x : Vec (Alg k) n) :
    (fourPolarOutputTwists S D).D z x=fun i ↦ eval x (geometric (D i)) := by
  funext i
  change eval (Fin.append z x) (geometric (rename (Fin.natAdd 0) (D i)))=_
  rw [geometric,MvPolynomial.map_rename,eval_rename,
    show Fin.append z x ∘ Fin.natAdd 0=x from funext fun j ↦ Fin.append_right z x j]
  rfl

private theorem fourPolarOutputTwists_value (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n)
    (w : Vec (Alg k) (0+m)) (x : Vec (Alg k) n) :
    (fourPolarOutputTwists S D).family.value w x=dot (back w) (fun i ↦ eval x (geometric (D i))) := by
  change eval _ (geometric 0)+dot _ ((fourPolarOutputTwists S D).D _ x)=_
  rw [fourPolarOutputTwists_D]
  simp [geometric]

private theorem fourPolarOutputTwists_size (n m b d : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n),
      complexity S b → (∀ i,(D i).totalDegree≤d) →
      (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x∈S ↔ x∈S) →
      (fourPolarOutputTwists S D).size B := by
  let N := 0+m
  let M := N+n
  let U := M+b
  obtain ⟨c,graphs⟩ := polynomialGraph_complexity M U (1+d)
  let B := max (max U c) (1+d)
  refine ⟨B,?_⟩
  intro k _ S D mask deg stable
  let T := fourPolarOutputTwists S D
  let J : Vec (Alg k) M →ₗ[Alg k] Vec (Alg k) n := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd N)
  let W := J ⁻¹' S
  have bound : complexity W U := complexity_linearPullback J mask
  let P : Poly (Alg k) M := ∑ i, X ((i.natAdd 0).castAdd n)*rename (Fin.natAdd N) (geometric (D i))
  have ddeg (i) : (geometric (D i)).totalDegree≤d := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg i
  have pdeg : P.totalDegree≤1+d := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans
    (Nat.add_le_add (by simp) ((totalDegree_rename_le ..).trans (ddeg i)))
  have value (z : Vec (Alg k) M) :
      T.family.value (front (n:=n) z) (back (m:=N) z)=eval z P := by
    rw [fourPolarOutputTwists_value]
    simp [P,dot,front,back,eval_rename,N,Function.comp_def]
    rfl
  have unit (z : Vec (Alg k) M) : T.family.unit (front (n:=n) z) (back (m:=N) z)=eval z 1 := by
    simp [T,Twists.family,fourPolarOutputTwists,geometric]
  have ub : U≤B := (le_max_left U c).trans (le_max_left ..)
  have cb : c≤B := (le_max_right U c).trans (le_max_left ..)
  have db : d≤B := (Nat.le_add_left d 1).trans (le_max_right ..)
  refine ⟨by simp [fourPolarOutputTwists],fun i ↦ (totalDegree_rename_le ..).trans ((deg i).trans db),
    (by simp [fourPolarOutputTwists]),?_,?_⟩
  · change complexity W B ∧ complexity (functionGraph W (fun z ↦ T.family.value (front (n:=n) z) (back (m:=N) z))) B ∧
      complexity (functionGraph W (fun z ↦ T.family.unit (front (n:=n) z) (back (m:=N) z))) B ∧
      regOn W (fun z ↦ T.family.value (front (n:=n) z) (back (m:=N) z)) ∧
      regOn W (fun z ↦ T.family.unit (front (n:=n) z) (back (m:=N) z)) ∧ _
    simp_rw [value,unit]
    exact ⟨bound.enlarge ub,(graphs _ W P bound pdeg).enlarge cb,(graphs _ W 1 bound (by simp)).enlarge cb,
      polynomialRegOn W P,polynomialRegOn W 1,fun _ _ ↦ by simp [Twists.family,fourPolarOutputTwists,geometric]⟩
  · intro σ w x
    refine ⟨stable σ x,fun _ ↦ ⟨?_,by simp [Twists.family,fourPolarOutputTwists,geometric]⟩⟩
    rw [fourPolarOutputTwists_value,fourPolarOutputTwists_value]
    have fixed : σ.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) := RingHom.ext fun a ↦ σ.commutes a
    have eq (i) : eval (extendVec σ.toRingHom x) (geometric (D i))=σ (eval x (geometric (D i))) := by
      have h := MvPolynomial.map_eval σ.toRingHom x (geometric (D i))
      rw [geometric,MvPolynomial.map_map,fixed] at h
      exact h.symm
    simp_rw [eq]
    simp [dot,back,extendVec,-Fin.natAdd_eq_addNat]

private theorem fourPolarOutputTwists_trace [Fintype k] (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n)
    (ψ : AddChar k ℂ) (w : Vec k m) :
    extensionSum (fourPolarOutputTwists S D).family (Algebra.ofId k (Alg k)) ψ (Fin.append (0:Vec k 0) w)=
      phaseSum ψ {x | geomGrid S x} (fun x ↦ dot w (fun i ↦ eval x (D i))) := by
  let ι := Algebra.ofId k (Alg k)
  have inv (a : k) : geometricValue ι (ι a)=a := Function.leftInverse_invFun ι.injective a
  have unit : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  have char (a : k) : extendChar (E:=k) ψ a=ψ a := by simp [extendChar]
  have ku (z x) : (fourPolarOutputTwists S D).family.unit z x=1 := by
    simp [Twists.family,fourPolarOutputTwists,geometric]
  unfold extensionSum phaseSum
  apply Finset.sum_congr rfl
  intro x _
  simp only [ku]
  change (if geomGrid S x then (quadraticChar k (geometricValue ι 1):ℂ)*extendChar ψ (geometricValue ι
    ((fourPolarOutputTwists S D).family.value (extendVec ι.toRingHom (Fin.append (0:Vec k 0) w)) (extendVec ι.toRingHom x))) else 0)=_
  rw [fourPolarOutputTwists_value]
  have backw : back (extendVec ι.toRingHom (Fin.append (0:Vec k 0) w))=extendVec ι.toRingHom w :=
    funext fun i ↦ congrArg ι (Fin.append_right ..)
  have val (i) : eval (extendVec ι.toRingHom x) (geometric (D i))=ι (eval x (D i)) :=
    (MvPolynomial.map_eval ι.toRingHom x (D i)).symm
  have dotmap : dot (extendVec ι.toRingHom w) (fun i ↦ ι (eval x (D i)))=ι (dot w (fun i ↦ eval x (D i))) := by
    simp [dot,extendVec]
  simp only [backw,val,dotmap,inv,unit,char,map_one,Int.cast_one,one_mul,Set.mem_ofPred_eq]

/-- For a finite-fibre polynomial output on an e-dimensional fixed mask,
`Claim.topDegreeTwists` bounds its trace outside a bounded-complexity locus of codimension e.
Both the trace and its frequencies retain the stated residue coordinates. -/
theorem fourPolar_outputTrace (top : Claim.topDegreeTwists) (n m b d : ℕ) :
    ∃ (a p : ℕ) (c : ℝ), 0<c ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
    ∀ (S : Set (Vec (Alg k) n)) (D : Fin m → Poly k n), complexity S b → (∀ i,(D i).totalDegree≤d) →
      (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x∈S ↔ x∈S) →
      (∀ y, (S ∩ {x | (fun i ↦ eval x (geometric (D i)))=y}).Finite) →
      ∀ (e : ℕ), 1≤e → affineDim S=e → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      ∃ E : Set (Vec (Alg k) m), complexity E a ∧ codimAtLeast E e ∧
        ∀ w : Vec k m, let A := phaseSum ψ {x | geomGrid S x} (fun x ↦ dot w (fun i ↦ eval x (D i)))
          ‖A‖≤c*residueSize k^e ∧ (¬geomGrid E w → ‖A‖≤c*residueSize k^((e:ℝ)-1/2)) := by
  obtain ⟨B,size⟩ := fourPolarOutputTwists_size n m b d
  obtain ⟨a,p,c,pos,estimate⟩ := top B
  refine ⟨a,p,c,pos,?_⟩
  intro k _ _ high S D mask deg stable finite e pe dim ψ nontriv
  let T := fourPolarOutputTwists S D
  have fib : T.finiteFibres := by
    intro z y
    apply (finite y).subset
    intro x hx
    exact ⟨hx.1,(fourPolarOutputTwists_D S D z x).symm.trans hx.2⟩
  obtain ⟨E,complex,cod,profile⟩ := estimate k high 0 n m T ψ nontriv rfl (size k S D mask deg stable) fib e pe
  have slice : {w | Fin.append (0:Vec (Alg k) 0) w∈joint E}=E 0 := by
    ext w
    simp only [Set.mem_ofPred_eq,joint,Fin.append_right,Fin.append_left]
  refine ⟨E 0,slice ▸ complex.fibre 0,cod 0 dim,?_⟩
  intro w
  have h := profile 0 w (by exact dim)
  simp only [T,fourPolarOutputTwists_trace,show extendVec (Algebra.ofId k (Alg k)).toRingHom (0:Vec k 0)=0
    from Subsingleton.elim ..] at h
  exact ⟨h.1,fun out ↦ h.2 (fun inside ↦ out (show geomGrid (E 0) w from inside))⟩

end DimensionGrowth
