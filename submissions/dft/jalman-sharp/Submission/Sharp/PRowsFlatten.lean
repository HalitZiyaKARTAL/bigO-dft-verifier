import Submission.Sharp.PSequence
import Submission.Sharp.UniformPanelTop

set_option autoImplicit false

/-! # Effective regrouping of a flat Fourier tensor into simultaneous rows -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Abel (Tone)
open Sharp.Abel.Shared (Rows)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 3600
variable {ι : Type} {b : Bench false ι} {D T : ι → Type}
  [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {s : Space b D} {G : ∀ i, Tone (D i)} {t : Space b T}
  {q k W : ι → ℕ} {r : Space b (fun i => Rows (q i))}
  {hw : b.PolyWord k} {cap : Small b.size (fun i => s.n i ^ k i)}
  {cap' : Small b.size (fun i => ((Space.fin hw).arr s cap).n i ^ r.n i)}

namespace RowLayout

abbrev row (r : Space b (fun i => Rows (q i))) (i : ι) : Rows (q i) ≃ Fin (q i*q i) :=
  (r.id i).trans (finCongr (by rw [←r.card];simp [Rows]))

def addr (r : Space b (fun i => Rows (q i))) (k : ι → ℕ) (i : ι) :
    (Rows (q i) × Fin (k i)) ≃ Fin (q i*q i*k i) :=
  (Equiv.prodCongr (row r i) (Equiv.refl _)).trans finProdFinEquiv

def unpack (r : Space b (fun i => Rows (q i))) (k : ι → ℕ) (i : ι) (V : Type) :
    (Fin (q i*q i*k i) → V) ≃ (Rows (q i) → Fin (k i) → V) :=
  ((addr r k i).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)
omit [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem effective (h : b.PolyWord (fun i => q i*q i*k i))
    (size : Small b.size fun i => s.n i^(q i*q i*k i)) :
    Func ((Space.fin h).arr s size) (r.arr ((Space.fin hw).arr s cap) cap')
      (fun i => unpack r k i (D i)) := by
  constructor
  intro κ c f e u p
  let t := (Space.fin hw).arr s cap
  refine Space.build (x:=r.via e) (y:=t.via e) (cap:=(cap'.reindex _).trans e.size)
    (v:=fun i => unpack r k (f i) (D (f i)) (u i)) ?_
  intro μ d a z v l
  let m := z.next e
  refine Space.build (x:=(Space.fin hw).via m) (y:=s.via m)
    (cap:=(cap.reindex _).trans m.size) (v:=fun i =>
      unpack r k _ _ (u (a i)) (v i)) ?_
  intro ν g y j w b
  let base := j.next m
  exact Space.read (x:=(Space.fin h).via base) (y:=s.via base)
    (cap:=(size.reindex _).trans base.size)
    (u:=fun i => addr r k _ (v (y i),w i)) (v:=fun i => u (a (y i)))
    (draw j (draw z p)) (b.add ((draw base hw).mul (draw j l)))

theorem transform (r : Space b (fun i => Rows (q i))) (k : ι → ℕ) (i : ι) (G : Tone (D i)) :
    (Abel.tensor (fun _ : Fin (q i*q i*k i) => G.matrix)).submatrix
      (unpack r k i (D i)).symm (unpack r k i (D i)).symm =
    Abel.tensor (fun _ : Rows (q i) => (G.power (Fin (k i))).matrix) := by
  ext x y
  rw [Matrix.submatrix_apply,Abel.tensor_apply,← Equiv.prod_comp (addr r k i),
    Fintype.prod_prod_type,Abel.tensor_apply]
  refine prod_congr rfl fun a _ => prod_congr rfl fun j _ => ?_
  change G.matrix (x ((addr r k i).symm (addr r k i (a,j))).1
    ((addr r k i).symm (addr r k i (a,j))).2)
      (y ((addr r k i).symm (addr r k i (a,j))).1
        ((addr r k i).symm (addr r k i (a,j))).2) = _
  rw [Equiv.symm_apply_apply]
  rfl
end RowLayout

theorem rowsFourier (h : Fourier s G t (fun i => q i*q i*k i) W) :
    Copies (r.arr ((Space.fin hw).arr s cap) cap') t (fun _ => 0)
      (fun i => Abel.tensor (fun _ : Rows (q i) => ((G i).power (Fin (k i))).matrix)) W := by
  obtain ⟨word,size,y⟩ := h
  have e := RowLayout.effective (r:=r) (hw:=hw) (cap:=cap) (cap':=cap') word size
  exact (y.perm (E:=fun i => (RowLayout.unpack r k i (D i)).symm) e.inv).congr
    fun i => RowLayout.transform r k i (G i)
end
end Sharp.Uniform.Zed.Panel
