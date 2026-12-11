/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopGrid
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineDisplacements
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The single- and multiple-scalar top loci on the original finite
grid. Both frequency twists occur before the geometric dimension count. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

theorem quadricZeroLine_top_supports (N : ℕ) : ∃ b, ∀ (k : Type) [Field k] [NeZero (2:k)]
    (F : Poly k (N+3)), F.IsHomogeneous 3 → ∀ (M : Mat k N), M.IsSymm →
    ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (g : Vec k 2), g≠0 → (∀ i, eval g (quadricZeroCentreRestriction B i)=0) →
    ∃ S T : Set (Vec (Alg k) ((N+3)+(N+3))), complexity S b ∧ codimAtLeast S (N+1) ∧
      complexity T b ∧ codimAtLeast T (2*N) ∧
      ∀ (x : Vec k ((N+3)+(N+3))), let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let top (u : k) := quadricZeroLineZeroOutput M B h w u ∧ quadricZeroLineTopTwists F g h w u
        (back (m:=N) h) 0≠0 → (∀ u, top u → geomGrid S x) ∧
          (∀ u v, u ≠ v → top u → top v → geomGrid T x) := by
  classical
  let n := N+3
  let c := n+(n+1)+1
  obtain ⟨b,chars⟩ := quadricZeroLine_topSet_complexity N c
  refine ⟨b,?_⟩
  intro k _ _ F cubic M sym B hom essential g ng root
  let ι := algebraMap k (Alg k)
  let g' := extendVec ι g
  have nG : g' ≠ 0 := fun eq ↦ ng (funext fun i ↦ (map_eq_zero ι).mp (congrFun eq i))
  let Z := (Set.univ : Set (Vec (Alg k) n))
  let D := quadricZeroCentreShiftPolynomials M B
  let A := quadricZeroLineMixedPolynomial F (quadricZeroLineDirection N g)
  let B' := C (2:k)*F
  let S := quadricZeroLineTopSet Z g' (fun i ↦ geometric (D i)) (geometric A) (geometric B')
  obtain ⟨H,cH,dH,memH⟩ := quadricZeroLine_freeDisplacements M sym B hom essential g ng root
  let T := quadricZeroLineTopSet H g' (fun _ ↦ 0) 0 0
  have cZ : complexity Z c := by
    let C₀ : Chart (Alg k) n := ⟨[],[]⟩
    exact ⟨by dsimp [c]; omega,[C₀],by simp [c],by simp [C₀,Chart.bounded],by simp [C₀,Chart.carrier,Z]⟩
  have degD (i) : (geometric (D i)).totalDegree ≤ 3 :=
    (((quadricZeroCentre_shiftPolynomials_homogeneous M B hom i).map ι).totalDegree_le).trans (by decide)
  have degA : (geometric A).totalDegree ≤ 3 := by
    change (MvPolynomial.map ι A).totalDegree ≤ 3
    simpa only [totalDegree,support_map_of_injective _ ι.injective] using quadricZeroLine_mixed_degree F cubic (quadricZeroLineDirection N g)
  have degB : (geometric B').totalDegree ≤ 3 := ((cubic.C_mul (2:k)).map ι).totalDegree_le
  have cS := chars (Alg k) Z g' _ _ _ cZ degD degA degB
  have cT : complexity T b := chars (Alg k) H g' (fun _ ↦ 0) 0 0 cH (by simp) (by simp) (by simp)
  have small := quadricZeroLine_topSet_dimension Z g' nG _ _ _ (d:=n) (affineDim_univ n).le ⟨_,cS⟩
  have free := quadricZeroLine_topSet_zero_dimension H g' nG (d:=5) dH ⟨_,cT⟩
  refine ⟨S,T,cS,Or.inr ⟨by omega,?_⟩,cT,Or.inr ⟨by omega,?_⟩,?_⟩
  · change affineDim S ≤ ↑((n+n)-(N+1))
    rw [show (n+n)-(N+1)=n+2 by dsimp [n]; omega]
    exact small
  · rw [show ((N+3)+(N+3))-(2*N)=5+1 by omega]
    exact free
  intro x h w top hp
  let E : Vec k N × (k × k) := ((fun i ↦ eval h (D i)),eval h A,eval h B')
  have freq (u : k) (hu : top u) : quadricZeroLineFrequency g h w=(-u) • E := by
    have eq := quadricZeroLine_top_conditions F M B g h w u hu.1 hu.2
    simpa only [E,B',map_mul,eval_C] using eq
  refine ⟨fun u hu ↦ quadricZeroLine_topSet_grid Z g D A B' x (-u) (Set.mem_univ _) hp (freq u hu),?_⟩
  intro u v distinct hu hv
  have delta : ((-u)-(-v)) • E=0 := by rw [sub_smul,←freq u hu,←freq v hv,sub_self]
  have zero := (smul_eq_zero.mp delta).resolve_left (sub_ne_zero.mpr (fun eq ↦ distinct (neg_inj.mp eq)))
  have Jzero : quadricZeroLineFrequency g h w=0 := by rw [freq u hu,zero,smul_zero]
  have d0 : quadricZeroCentreShift M B (front h) (back h)=0 := by
    have eq := congrArg Prod.fst zero
    change (fun i ↦ eval h (D i))=0 at eq
    funext i
    have ev := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
    rw [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at ev
    exact ev.symm.trans (congrFun eq i)
  have onBase := memH (front h) (back h) hp d0
  rw [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at onBase
  have hit := quadricZeroLine_topSet_grid H g (fun _ ↦ 0) 0 0 x 0 onBase hp
    (by rw [zero_smul]; exact Jzero)
  simpa [T,geometric] using hit

end DimensionGrowth
