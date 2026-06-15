# =================================================================
# MODELO MULTICENÁRIO : CADEIA DE SUPRIMENTOS (S&OP)
# Disciplina: Planejamento e Controle da Produção (PCP) - UFMG
# =================================================================

# -----------------------------------------------------------------
# CONJUNTOS (SETS)
# -----------------------------------------------------------------
set C;    # Clientes (C1, C2)
set V;    # Fornecedores (V1, V2)
set F;    # Fábricas/Plantas (F1, F2)
set DC;   # Centros de Distribuição (DC1, DC2)
set T;    # Períodos/Meses (1, 2)
set M;    # Modais de Transporte (M1: Trem, M2: Caminhão)
set SEN;  # Cenários do S&OP (Pessimista, Base, Otimista)

set X;    # Componentes (X1: Cana, X2: Aditivo)
set Y;    # Produtos Acabados (Y1: Normal, Y2: Aditivado)

set L := C union V union F union DC; # Todos os nós da localidade
set P := X union Y;                  # Todos os itens

set R;    # Recursos/Máquinas de produção (RA, RB, RC, RD)

# -----------------------------------------------------------------
# PARÂMETROS GERAIS
# -----------------------------------------------------------------
param DM{C, Y, T};         # Matriz de Demanda Base
param DM_fator{SEN};       # Multiplicador de demanda de cada cenário
param A_v{P, V, T};        # Disponibilidade de itens nos fornecedores
param LS{L, P} default 1;  # Tamanho dos lotes múltiplos
param E0{L, P};            # Estoque inicial (Período t=0)
param SS;                  # Estoque de segurança
param MM;                  # Estoque máximo

param T_mw{L, L, M} default 0;       # Capacidade limite de transporte por rota
param C_in{DC, T} default 0;         # Capacidade de manuseio de entrada no CD
param C_out{DC, T} default 0;        # Capacidade de manuseio de saída no CD

param BIL{X, Y};           # Lista de Materiais
param REC{R, Y};           # Tempo unitário de consumo do recurso R para o produto Y
param CAP{R, T};           # Capacidade nominal disponível do recurso R no período T

# -----------------------------------------------------------------
# PARÂMETROS DE CUSTOS E PREÇOS (Conforme Enunciado)
# -----------------------------------------------------------------
param CP{F, Y} default 20.0;     # Custo variável de produção padrão
param CA{V, P} default 1.0;      # Custo de aquisição (Indexado em P para englobar X e Y)
param CS{L, P} default 0.0;      # Custo de estoque padrão
param CT{L, L, P} default 10.0;  # Custo logístico unitário
param CX{R} default 100.0;       # Custo da hora extra por máquina
param preco{C, Y} default 100.0; # Preço de venda

# -----------------------------------------------------------------
# VARIÁVEIS DE DECISÃO
# -----------------------------------------------------------------
var ap{F, Y, T, sc in SEN} >= 0, integer;       # Quantidade a produzir
var b{F, X, T, sc in SEN} >= 0;                 # Consumo de matéria-prima
var estoque{L, P, 0..2, sc in SEN} >= 0;        # Nível de estoque 
var tx{L, L, P, M, T, sc in SEN} >= 0, integer; # Fluxo de transporte
var de{C, Y, T, sc in SEN} >= 0, integer;       # Demanda atendida
var cl{R, T, sc in SEN} >= 0, <= 10;            # Horas extras limitadas a 10h

# Variáveis auxiliares para os Lotes Múltiplos
var lotes_prod{F, Y, T, sc in SEN} >= 0, integer;       
var lotes_compra{V, L, P, M, T, sc in SEN} >= 0, integer; 

# -----------------------------------------------------------------
# FUNÇÃO OBJETIVO (DRE Integrada)
# -----------------------------------------------------------------
maximize Lucro_Mundial:
    sum{sc in SEN} (
        sum{c in C, y in Y, t in T} (preco[c,y] * de[c,y,t,sc]) 
        - sum{c in C, y in Y, t in T} (0.05 * preco[c,y] * de[c,y,t,sc]) # Imposto de 5%
        - sum{r in R, t in T} 500.0                                      # Custo Fixo de R$500
        - sum{f in F, y in Y, t in T} (CP[f,y] * ap[f,y,t,sc])
        - sum{v in V, j in L, p in P, m in M, t in T} (CA[v,p] * tx[v,j,p,m,t,sc])
        - sum{l in L, p in P, t in T} (CS[l,p] * estoque[l,p,t,sc])
        - sum{i in L, j in L, p in P, m in M, t in T} (CT[i,j,p] * tx[i,j,p,m,t,sc])
        - sum{r in R, t in T} (CX[r] * cl[r,t,sc])
    );

# -----------------------------------------------------------------
# RESTRIÇÕES DO MODELO
# -----------------------------------------------------------------

# 1. Condições iniciais de inventário
s.t. Inventario_Inicial{l in L, p in P, sc in SEN}:
    estoque[l,p,0,sc] = E0[l,p];

# 2. Estoque de Segurança e Estoque Máximo (CORRIGIDO)
# Aplica-se às Fábricas e CDs, exceto para componentes (X) nos CDs
s.t. Limite_Estoque_Seguranca{l in {F union DC}, p in P, t in T, sc in SEN: not (l in DC and p in X)}:
    estoque[l,p,t,sc] >= SS;

s.t. Limite_Estoque_Maximo{l in {F union DC}, p in P, t in T, sc in SEN: not (l in DC and p in X)}:
    estoque[l,p,t,sc] <= MM;

# 3. Equação de Balanço de Massa
s.t. Balanco_Massa{l in L, p in P, t in T, sc in SEN}:
    estoque[l,p,t-1,sc]
    + (if l in F and p in Y then ap[l,p,t,sc] else 0)
    + sum{i in L, m in M} tx[i,l,p,m,t,sc]
    =
    estoque[l,p,t,sc]
    + (if l in F and p in X then b[l,p,t,sc] else 0)
    + (if l in C and p in Y then de[l,p,t,sc] else 0)
    + sum{j in L, m in M} tx[l,j,p,m,t,sc];

# 4. Explosão de Necessidades de Materiais (BOM)
s.t. Calculo_Consumo_MP{f in F, x in X, t in T, sc in SEN}:
    b[f,x,t,sc] = sum{y in Y} BIL[x,y] * ap[f,y,t,sc];

# 5. Restrição de Capacidade de Recursos nas Fábricas
s.t. Capacidade_F1{r in R, t in T, sc in SEN: r = 'RA' or r = 'RB'}:
    sum{y in Y} REC[r,y] * ap['F1',y,t,sc] <= CAP[r,t] + cl[r,t,sc];

s.t. Capacidade_F2{r in R, t in T, sc in SEN: r = 'RC' or r = 'RD'}:
    sum{y in Y} REC[r,y] * ap['F2',y,t,sc] <= CAP[r,t] + cl[r,t,sc];

# 6. Limite Superior de Vendas
s.t. Limite_Demanda{c in C, y in Y, t in T, sc in SEN}:
    de[c,y,t,sc] <= DM[c,y,t] * DM_fator[sc];

# 7. Capacidade de Transporte dos Modais
s.t. Limite_Capacidade_Modal{i in L, j in L, m in M, t in T, sc in SEN}:
    sum{p in P} tx[i,j,p,m,t,sc] <= T_mw[i,j,m];

# 8. Limites de Manuseio dos CDs
s.t. Capacidade_Inbound_CD{dc in DC, t in T, sc in SEN}:
    sum{i in L, p in P, m in M} tx[i,dc,p,m,t,sc] <= C_in[dc,t];

s.t. Capacidade_Outbound_CD{dc in DC, t in T, sc in SEN}:
    sum{j in L, p in P, m in M} tx[dc,j,p,m,t,sc] <= C_out[dc,t];

# 9. Limite de Disponibilidade dos Fornecedores
s.t. Disponibilidade_Fornecedor{v in V, p in P, t in T, sc in SEN}:
    sum{j in L, m in M} tx[v,j,p,m,t,sc] <= A_v[p,v,t];

# 10. Lotes Múltiplos
s.t. Lotes_Multiplos_Producao{f in F, y in Y, t in T, sc in SEN}:
    ap[f,y,t,sc] = lotes_prod[f,y,t,sc] * LS[f,y];

s.t. Lotes_Multiplos_Compras{v in V, j in L, p in P, m in M, t in T, sc in SEN}:
    tx[v,j,p,m,t,sc] = lotes_compra[v,j,p,m,t,sc] * LS[v,p];

# 11. Fluxo Lógico: Impede que Componentes saiam da Fábrica
s.t. Bloqueio_Saida_X_Fabrica{f in F, j in L, x in X, m in M, t in T, sc in SEN}:
    tx[f,j,x,m,t,sc] = 0;

# -----------------------------------------------------------------
# GERAÇÃO DE OUTPUT FORMATADO
# -----------------------------------------------------------------
solve;

printf "\n===================================================================\n";
printf "          RESUMO COMPARATIVO DOS CENARIOS DE S&OP                  \n";
printf "===================================================================\n";
printf " CENARIO        | RECEITA TOTAL   | CUSTO TOTAL     | LUCRO OPERACIONAL\n";
printf "-------------------------------------------------------------------\n";
for {sc in SEN} {
    printf " %-14s | $ %13.2f | $ %13.2f | $ %13.2f\n", sc,
        sum{c in C, y in Y, t in T} (preco[c,y] * de[c,y,t,sc]),
        (sum{c in C, y in Y, t in T} (0.05 * preco[c,y] * de[c,y,t,sc]) +
         sum{r in R, t in T} 500.0 +
         sum{f in F, y in Y, t in T} (CP[f,y] * ap[f,y,t,sc]) +
         sum{v in V, j in L, p in P, m in M, t in T} (CA[v,p] * tx[v,j,p,m,t,sc]) +
         sum{l in L, p in P, t in T} (CS[l,p] * estoque[l,p,t,sc]) +
         sum{i in L, j in L, p in P, m in M, t in T} (CT[i,j,p] * tx[i,j,p,m,t,sc]) +
         sum{r in R, t in T} (CX[r] * cl[r,t,sc])),
        (sum{c in C, y in Y, t in T} (preco[c,y] * de[c,y,t,sc]) -
         (sum{c in C, y in Y, t in T} (0.05 * preco[c,y] * de[c,y,t,sc]) +
          sum{r in R, t in T} 500.0 +
          sum{f in F, y in Y, t in T} (CP[f,y] * ap[f,y,t,sc]) +
          sum{v in V, j in L, p in P, m in M, t in T} (CA[v,p] * tx[v,j,p,m,t,sc]) +
          sum{l in L, p in P, t in T} (CS[l,p] * estoque[l,p,t,sc]) +
          sum{i in L, j in L, p in P, m in M, t in T} (CT[i,j,p] * tx[i,j,p,m,t,sc]) +
          sum{r in R, t in T} (CX[r] * cl[r,t,sc])));
}
printf "===================================================================\n\n";

for {sc in SEN} {
    printf "===================================================================\n";
    printf "  DETALHAMENTO DO CENARIO: %s \n", sc;
    printf "===================================================================\n\n";
    
    printf "--- DEMONSTRACAO DE RESULTADO (DRE) ---\n";
    for {t in T} {
        printf "  Periodo %d:\n", t;
        printf "    (+) Receita de Vendas:              $ %.2f\n", sum{c in C, y in Y} (preco[c,y] * de[c,y,t,sc]);
        printf "    (-) Imposto Sobre Vendas (5%%):      $ %.2f\n", sum{c in C, y in Y} (0.05 * preco[c,y] * de[c,y,t,sc]);
        printf "    (-) Custo Fixo de Operacao:         $ %.2f\n", sum{r in R} 500.0;
        printf "    (-) Custo Variavel de Producao:     $ %.2f\n", sum{f in F, y in Y} (CP[f,y] * ap[f,y,t,sc]);
        printf "    (-) Custo Variavel de Compra:       $ %.2f\n", sum{v in V, j in L, p in P, m in M} (CA[v,p] * tx[v,j,p,m,t,sc]);
        printf "    (-) Custo Variavel de Estoque:      $ %.2f\n", sum{l in L, p in P} (CS[l,p] * estoque[l,p,t,sc]);
        printf "    (-) Custo Variavel de Transporte:   $ %.2f\n", sum{i in L, j in L, p in P, m in M} (CT[i,j,p] * tx[i,j,p,m,t,sc]);
        printf "    (-) Custo Variavel de Hora-Extra:   $ %.2f\n", sum{r in R} (CX[r] * cl[r,t,sc]);
    }
    printf "\n  --- PLANO OPERACIONAL AGREGADO (%s) ---\n", sc;
    for {t in T} {
        for {f in F, y in Y: ap[f,y,t,sc] > 0} {
            printf "    [Mes %d] Produzir %d barris de %s na Fabrica %s\n", t, ap[f,y,t,sc], y, f;
        }
        for {c in C, y in Y: de[c,y,t,sc] > 0} {
            printf "    [Mes %d] Entregar %d barris de %s para Cliente %s\n", t, de[c,y,t,sc], y, c;
        }
    }
    printf "\n";
}

# -----------------------------------------------------------------
# TABELA DE DADOS DE ENTRADA (DATA SECTION)
# -----------------------------------------------------------------
data;

set C  := C1 C2;
set V  := V1 V2;
set F  := F1 F2;
set DC := DC1 DC2;
set X  := X1 X2;
set Y  := Y1 Y2;
set R  := RA RB RC RD;
set T  := 1 2;
set M  := M1 M2;

set SEN := Pessimista Base Otimista;

param DM_fator :=
Pessimista 0.8
Base       1.0
Otimista   1.1 ;

# --- MATRIZ DE DEMANDA ---
param DM :=
C1 Y1 1  1
C2 Y1 1 13
C1 Y2 1  4
C2 Y2 1 27
C1 Y1 2  9
C2 Y1 2  6
C1 Y2 2 21
C2 Y2 2 11 ;

# --- DISPONIBILIDADE DE ITENS NOS FORNECEDORES ---
param A_v :=
[*,*,1]: V1 V2 :=
     X1  50 10
     X2  10 50
     Y1  10  0
     Y2  10  0
[*,*,2]: V1 V2 :=
     X1  50 10
     X2  10 50
     Y1  10  0
     Y2  10  0 ;

# --- TAMANHO DOS LOTES MÚLTIPLOS ---
param LS :=
F1 Y1  5
F1 Y2  1
F2 Y1  5
F2 Y2  1
V1 X1 10
V1 X2 10
V2 X1 10
V2 X2 10 ;

# --- ESTOQUE INICIAL - t=0 ---
param E0 default 0 :=
DC1 Y1   5
DC1 Y2   5
DC2 Y1   5
DC2 Y2   5
F1  X1 100
F1  X2 100
F1  Y1   5
F1  Y2   5
F2  X1 100
F2  X2 100
F2  Y1   5
F2  Y2   5 ;

# --- ESTOQUES DE SEGURANÇA E MÁXIMOS ---
param SS := 10;
param MM := 100;

# --- CAPACIDADE DOS MODAIS DE TRANSPORTE ---
param T_mw :=
[*,*,M1]: C1 C2 F1 F2 DC1 DC2 :=
     DC1   10 10  0  0   0   0
     DC2   10 10  0  0   0   0
     F1     0  0  0  0  10  10
     F2     0  0  0  0  10  10
     V1     0  0 10 10   0   0
     V2     0  0 10 10   0   0
[*,*,M2]: C1 C2 F1 F2 DC1 DC2 :=
     DC1   20 20  0  0   0   0
     DC2   20 20  0  0   0   0
     F1     0  0  0  0  20  20
     F2     0  0  0  0  20  20
     V1     0  0 20 20   0   0
     V2     0  0 20 20   0   0 ;

# --- CAPACIDADE DE MANUSEIO DOS CDs ---
param C_in :=
DC1 1 50
DC1 2 50
DC2 1 50
DC2 2 50 ;

param C_out :=
DC1 1 50
DC1 2 50
DC2 1 50
DC2 2 50 ;

# --- DADOS PADRÃO DE ENGENHARIA ---
param BIL :  Y1  Y2 :=
      X1    2.0 2.0
      X2    1.0 1.0 ;

param REC :  Y1   Y2 :=
      RA    1.0  1.0
      RB    1.0  1.0
      RC    1.0  1.0
      RD    1.0  1.0 ;

param CAP :   1    2 :=
      RA    50   50
      RB    50   50
      RC    50   50
      RD    50   50 ;

# --- MATRIZ DE CUSTOS DE AQUISIÇÃO (CA) NOS FORNECEDORES ---
param CA :=
V1 X1  1.0
V1 X2  1.0
V1 Y1 40.0
V1 Y2 50.0
V2 X1  1.0
V2 X2  1.0
V2 Y1 40.0
V2 Y2 50.0 ;

# --- MATRIZ DE CUSTO VARIÁVEL DE PRODUÇÃO (CP) ---
param CP :=
F2 Y1 10.0 ;

# --- MATRIZ DE CUSTO DE ESTOQUE (CS) ---
param CS :=
F1 Y1 1.0
F1 Y2 1.0
F2 Y1 1.0
F2 Y2 1.0 ;

end;