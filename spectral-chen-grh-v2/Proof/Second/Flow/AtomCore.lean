namespace Second.Flow.Atoms

def atomCharge (m : Nat) : Nat := (m-1)*((100000000000000+(m-3))/(m-2))

def atomTest (n m s w : Nat) : Nat → Bool
  | 0 => decide (m=n)
  | k+1 =>
    let d := w%1024
    if d=0 then
      decide (atomCharge m ≤ s) && atomTest n (m-2) (s-atomCharge m) (w/1024) k
    else decide (1 < d ∧ d < m ∧ m%d = 0) && atomTest n (m-2) s (w/1024) k

def AtomValid (j b : Nat) : Prop := ∃ n m w k : Nat,
  (decide (3 ≤ n ∧ n%2=1 ∧ m%2=1 ∧ m=n+2*k ∧
    n*10000000000^(j-1) ≤ 10317434074^(j-1) ∧
    10317434075^j < (m+2)*10000000000^j) && atomTest n m b w k)=true

end Second.Flow.Atoms
