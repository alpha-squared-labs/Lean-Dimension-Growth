/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull

/-! The two larger normal kernels are determined by the polars of the
original cubic along its free space. This recovers both over the ground
field even when the entire presentation was chosen over its closure. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem descend (W : Submodule (Alg K) (Vec (Alg K) n))
    (stable : ∀ (σ : Alg K ≃ₐ[K] Alg K) v, v∈W → extendVec σ.toRingHom v∈W) :
    baseSpace (planeFieldPoints K W)=W := by
  apply baseSpace_of_galoisStable
  intro σ
  refine Set.Subset.antisymm ?_ (fun v hv ↦ ⟨_,stable σ.symm v hv,?_⟩)
  · rintro _ ⟨x,hx,rfl⟩
    exact stable σ x hx
  · exact funext fun i ↦ σ.apply_symm_apply (v i)

/-- The three-normal kernel is the common space of translation symmetries
of the free polars. Their simultaneous zero set is the two-normal kernel. -/
theorem groundPolarFlag (F : Poly K n) (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4)
    (onto : Function.Surjective L)
    (form : ∀ v,eval v (geometric F)=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G)
    (S : Submodule K (Vec K n)) (free : ∀ h,h∈baseSpace S ↔ (L h).2=0) :
    ∃ R T : Submodule K (Vec K n),
      (∀ v,v∈baseSpace R ↔ Fin.tail (L v).2=0) ∧
      (∀ v,v∈baseSpace T ↔ (L v).2 1=0 ∧ (L v).2 2=0) ∧
      S≤R ∧ R≤T ∧ finrank K S+4=n ∧ finrank K R+3=n ∧ finrank K T+2=n ∧
      (∀ h∈S,∀ v∈R,∀ x,eval (x+v) (polar F h)=eval x (polar F h)) ∧
      (∀ h∈S,∀ x∈T,eval x (polar F h)=0) := by
  let k := Alg K
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let P := (LinearMap.funLeft k k Fin.succ).comp N
  let B := (LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)).comp N
  let M := fiveSingleLineNormal G cubic
  have normal (x) : eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual := by
    rw [fiveSingleLineNormal_value]; exact form x
  have value (h) (hh : h∈baseSpace S) (x) : eval x (polar (geometric F) h)=
      dot (L h).1 (ternarySquareCentreMap (P x)) := by
    rw [normalModel_freePolar M L normal h ((free h).mp hh),eval_linearPullback]
    change eval (N x) (∑ i,(L h).1 i • M.outputs i)=dot (L h).1 (ternarySquareCentreMap (P x))
    rw [←show M.mapValue (N x)=ternarySquareCentreMap (P x) from fiveSingleLineNormal_value G cubic _]
    simp [dot,NormalForms.mapValue,map_sum,smul_eq_C_mul]
  have allCoefficients (i : Fin 5) : ∃ h∈baseSpace S,(L h).1=Pi.single i 1 := by
    obtain ⟨h,eq⟩ := onto (Pi.single i 1,0)
    exact ⟨h,(free h).mpr (congrArg Prod.snd eq),congrArg Prod.fst eq⟩
  have surN : Function.Surjective N := fun x ↦ (onto (0,x)).imp fun _ eq ↦ congrArg Prod.snd eq
  have surP : Function.Surjective P := fun z ↦ (surN (Fin.cons 0 z)).imp fun _ eq ↦ by
    change Fin.tail (N _)=z
    rw [eq,Fin.tail_cons]
  have surB : Function.Surjective B := fun z ↦ (surN ![0,z 0,z 1,0]).imp fun x eq ↦ by
    change (LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)) (N x)=z
    rw [eq]
    exact funext fun i ↦ by fin_cases i <;> rfl
  have radical (v) : v∈P.ker ↔ ∀ h∈baseSpace S,∀ x,
      eval (x+v) (polar (geometric F) h)=eval x (polar (geometric F) h) := by
    constructor
    · intro mem h hh x
      rw [value _ hh,value _ hh,map_add,show P v=0 from mem,add_zero]
    intro stable
    apply squareCentre_translation
    intro z
    obtain ⟨x,hx⟩ := surP z
    funext i
    obtain ⟨h,hh,unit⟩ := allCoefficients i
    have e := stable h hh x
    rw [value _ hh,value _ hh,map_add,hx,unit] at e
    simpa [dot,Pi.single_apply] using e
  have base (x) : x∈B.ker ↔ ∀ h∈baseSpace S,eval x (polar (geometric F) h)=0 := by
    constructor
    · intro mem h hh
      have hx : (P x) 0=0 := congrFun (show B x=0 from mem) 0
      have hy : (P x) 1=0 := congrFun (show B x=0 from mem) 1
      rw [value _ hh,show ternarySquareCentreMap (P x)=0 from funext fun i ↦ by
        fin_cases i <;> simp [ternarySquareCentreMap,hx,hy]]
      simp [dot]
    intro zero
    have sq (i : Fin 5) : ternarySquareCentreMap (P x) i=0 := by
      obtain ⟨h,hh,unit⟩ := allCoefficients i
      simpa [value _ hh,unit,dot,Pi.single_apply] using zero h hh
    exact funext fun i ↦ by
      fin_cases i
      · exact eq_zero_of_pow_eq_zero (show (P x) 0^2=0 from sq 0)
      · exact eq_zero_of_pow_eq_zero (show (P x) 1^2=0 from sq 2)
  have recover (σ : k ≃ₐ[K] k) (v : Vec k n) : extendVec σ.toRingHom (extendVec σ.symm.toRingHom v)=v :=
    funext fun i ↦ σ.apply_symm_apply (v i)
  have prior (σ : k ≃ₐ[K] k) {h} (hh : h∈baseSpace S) : extendVec σ.symm.toRingHom h∈baseSpace S := by
    rw [←geometricPlaneAction_baseSpace σ.symm S]
    exact ⟨h,hh,rfl⟩
  have descR := descend P.ker fun σ v hv ↦ (radical _).mpr (by
    intro h hh x
    let c := extendVec (n:=n) σ.toRingHom
    let x' := extendVec σ.symm.toRingHom x
    let h' := extendVec σ.symm.toRingHom h
    have pair : c (x'+v) = x+c v :=
      (funext fun i ↦ σ.map_add (x' i) (v i)).trans (congrArg (·+c v) (recover σ x))
    change eval (x+c v) (polar (geometric F) h)=eval x (polar (geometric F) h)
    calc
      _ = eval (c (x'+v)) (polar (geometric F) (c h')) := by rw [pair,show c h'=h from recover σ h]
      _ = _ := conjugatePolar_eval σ F h' (x'+v)
      _ = σ (eval x' (polar (geometric F) h')) := congrArg σ ((radical _).mp hv h' (prior σ hh) x')
      _ = eval x (polar (geometric F) h) := (conjugatePolar_eval σ F h' x').symm.trans (by rw [recover,recover]))
  have descT := descend B.ker fun σ x hx ↦ (base _).mpr (by
    intro h hh
    let h' := extendVec σ.symm.toRingHom h
    have eq := conjugatePolar_eval σ F h' x
    rw [show extendVec σ.toRingHom h'=h from recover σ h,(base _).mp hx h' (prior σ hh),map_zero] at eq
    exact eq)
  let R := planeFieldPoints K P.ker
  let T := planeFieldPoints K B.ker
  let φ := algebraMap K k
  have lift {V : Submodule K (Vec K n)} {v} (hv : v∈V) : extendVec φ v∈baseSpace V :=
    Submodule.subset_span ⟨v,hv,rfl⟩
  have nS : N.ker=baseSpace S := Submodule.ext fun x ↦ (free x).symm
  have dim {m : ℕ} (A : Vec k n →ₗ[k] Vec k m) (sur : Function.Surjective A) :
      finrank k A.ker+m=n := by
    have d := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at d
    exact (Nat.add_comm ..).trans d
  refine ⟨R,T,fun v ↦ descR ▸ Iff.rfl,fun v ↦ ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change v∈baseSpace (planeFieldPoints K B.ker) ↔ _
    rw [descT]
    exact ⟨fun h ↦ ⟨congrFun (show B v=0 from h) 0,congrFun (show B v=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  · intro h hh
    change P (extendVec φ h)=0
    change Fin.tail (L (extendVec φ h)).2=0
    rw [(free _).mp (lift hh)]
    rfl
  · intro h hh
    exact funext fun i ↦ by fin_cases i <;> first | exact congrFun (show P (extendVec φ h)=0 from hh) 0
                                                  | exact congrFun (show P (extendVec φ h)=0 from hh) 1
  · rw [←baseSpace_finrank S,←nS]
    exact dim N surN
  · rw [←baseSpace_finrank R,show baseSpace R=P.ker from descR]
    exact dim P surP
  · rw [←baseSpace_finrank T,show baseSpace T=B.ker from descT]
    exact dim B surB
  · intro h hh v hv x
    apply φ.injective
    rw [evalPolar_extension,evalPolar_extension]
    change eval (extendVec φ (x+v)) (polar (geometric F) (extendVec φ h))=_
    rw [show extendVec φ (x+v)=extendVec φ x+extendVec φ v from funext fun i ↦ φ.map_add ..]
    exact (radical _).mp hv _ (lift hh) _
  · intro h hh x hx
    apply φ.injective
    rw [evalPolar_extension,map_zero]
    exact (base _).mp hx _ (lift hh)

end DimensionGrowth.FiveSingleLine
