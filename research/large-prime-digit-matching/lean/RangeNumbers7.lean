import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree001 : Tree := .b 5 [.b 5 [.c [5,7,39,33,4,9],.c [5,7,39,33,1,9],.c [5,7,39,33,1,4],.c [5,7,39,1,9,33],.c [5,7,39,1,33,4],.c [5,23,1,4,9,33],.c [5,7,39,1,4,33]],.b 5 [.c [5,7,39,4,9,36],.c [5,7,39,1,9,4],.c [5,7,39,1,4,9],.c [5,7,39,1,9,33],.c [5,7,39,1,4,9],.c [5,23,1,4,9,33],.c [5,7,39,1,4,33]],.b 5 [.c [5,7,39,4,9,41],.c [5,7,39,1,9,4],.c [5,7,39,1,4,9],.c [5,7,39,1,9,33],.c [5,7,39,1,9,4],.c [5,23,1,4,9,33],.c [5,7,39,1,4,33]],.b 5 [.c [5,7,39,4,9,36],.c [5,7,39,36,4,9],.c [5,7,39,4,36,1],.c [5,7,39,36,1,9],.c [5,7,39,36,1,4],.c [5,23,4,1,9,36],.c [5,7,39,4,1,36]],.b 5 [.c [5,7,39,4,9,36],.c [5,7,39,4,9,1],.c [5,7,39,4,9,1],.c [5,7,39,1,9,41],.c [5,7,39,1,4,9],.c [5,23,1,4,9,36],.c [5,7,39,1,4,36]],.b 5 [.c [5,7,39,4,9,36],.c [5,7,39,9,41,33],.c [5,7,39,4,36,33],.c [5,7,39,1,9,33],.c [5,7,39,1,33,36],.c [5,39,1,4,9,33],.c [5,7,39,1,4,33]],.b 5 [.c [5,7,39,9,4,41],.c [5,7,39,9,41,1],.c [5,7,39,41,4,9],.c [5,7,39,9,1,41],.c [5,7,39,41,1,9],.c [5,23,9,1,4,41],.c [5,7,39,41,1,4]]]
theorem pass001 : Refutes rec001 := from_check rec001 tree001 (by decide +kernel)
def tree008 : Tree := .b 3 [.b 3 [.c [3,7,39,33,8,5],.c [3,7,39,33,8,40],.c [3,7,39,1,10,24],.c [3,7,39,1,8,26],.c [3,23,1,8,33,40],.c [3,7,39,1,10,24],.c [3,7,39,1,8,26]],.b 3 [.c [3,7,39,8,5,33],.c [3,7,39,8,1,26],.c [3,7,39,1,10,24],.c [3,7,39,1,8,33],.c [3,23,1,8,33,40],.c [3,7,39,1,10,24],.c [3,7,39,1,8,21]],.b 3 [.c [3,7,39,8,5,17],.c [3,7,39,8,5,17],.c [3,7,39,1,8,21],.c [3,7,39,1,8,21],.c [3,23,1,8,40,33],.c [3,7,39,1,10,33],.c [3,7,39,8,1,40]],.b 3 [.c [3,7,39,5,8,17],.c [3,7,39,5,8,17],.c [3,7,39,1,10,24],.c [3,7,39,1,8,20],.c [3,23,1,8,33,18],.c [3,7,39,1,10,24],.c [3,7,39,1,8,18]],.b 3 [.c [3,7,39,8,5,17],.c [3,7,39,8,5,17],.c [3,7,39,1,10,20],.c [3,7,39,1,8,20],.c [3,39,1,8,33,40],.c [3,7,39,1,10,18],.c [3,7,39,1,8,18]],.b 3 [.c [3,7,39,8,5,17],.c [3,7,39,8,5,17],.c [3,7,39,40,1,33],.c [3,7,39,8,1,21],.c [3,23,8,1,40,33],.c [3,7,39,40,1,10],.c [3,7,39,8,1,21]],.b 3 [.c [3,7,39,5,8,17],.c [3,7,39,5,8,17],.c [3,7,39,1,10,20],.c [3,7,39,1,8,20],.c [3,23,1,10,24,42],.c [3,7,39,1,10,18],.c [3,7,39,1,8,18]]]
theorem pass008 : Refutes rec008 := from_check rec008 tree008 (by decide +kernel)
def tree019 : Tree := .b 7 [.b 7 [.c [7,10,42,33,4],.c [7,10,42,33,1],.c [7,10,42,1,4],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,26,1,4,33]],.b 7 [.c [7,10,42,4,3],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,10,42,1,6],.c [7,10,42,4,1],.c [7,26,1,4,33]],.b 7 [.c [7,10,42,3,4],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,26,1,4,33]],.b 7 [.c [7,10,42,4,3],.c [7,10,42,36,4],.c [7,10,42,4,1],.c [7,10,42,36,1],.c [7,10,42,4,1],.c [7,26,4,1,36]],.b 7 [.c [7,10,42,3,4],.c [7,10,42,3,4],.c [7,10,42,1,4],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,26,1,6,20]],.b 7 [.c [7,10,42,4,3],.c [7,10,42,33,36],.c [7,10,42,1,4],.c [7,10,42,1,6],.c [7,10,42,1,4],.c [7,42,1,4,33]]]
theorem pass019 : Refutes rec019 := from_check rec019 tree019 (by decide +kernel)
def tree021 : Tree := .b 10 [.b 10 [.c [10,9,8,33,41,22],.c [10,9,8,1,22,41],.c [10,33,41,9,1,8],.c [10,1,9,8,19,33],.c [10,1,8,9,41,33],.c [10,1,9,33,41,22],.c [10,1,8,25,20,33]],.b 10 [.c [10,9,8,33,40,19],.c [10,9,8,1,22,33],.c [10,1,8,9,41,33],.c [10,1,9,8,19,33],.c [10,1,8,9,41,33],.c [10,9,1,33,24,19],.c [10,25,1,6,24,33]],.b 10 [.c [10,9,41,8,33,18],.c [10,9,41,8,1,33],.c [10,9,41,8,1,20],.c [10,9,41,1,33,8],.c [10,9,41,1,8,18],.c [10,9,41,1,33,18],.c [10,41,33,1,8,18]],.b 10 [.c [10,9,4,40,41,19],.c [10,8,9,1,22,33],.c [10,8,1,9,41,33],.c [10,9,1,8,19,41],.c [10,8,1,9,41,40],.c [10,9,1,41,19,33],.c [10,25,1,6,33,24]],.b 10 [.c [10,9,41,8,40,20],.c [10,9,41,8,40,1],.c [10,9,41,8,1,20],.c [10,9,41,1,8,40],.c [10,9,41,1,8,18],.c [10,9,41,1,40,20],.c [10,41,40,8,1,20]],.b 10 [.c [10,8,9,41,40,22],.c [10,8,9,41,22,1],.c [10,8,1,9,41,40],.c [10,9,41,40,1,33],.c [10,8,1,9,18,40],.c [10,9,41,40,1,33],.c [10,8,1,25,18,35]],.b 10 [.c [10,9,41,8,40,33],.c [10,9,41,8,40,22],.c [10,41,9,8,1,20],.c [10,9,41,1,8,19],.c [10,41,9,1,8,18],.c [10,9,41,1,33,40],.c [10,41,40,33,1,8]]]
theorem pass021 : Refutes rec021 := from_check rec021 tree021 (by decide +kernel)
def tree024 : Tree := .b 7 [.b 7 [.c [10,42,3,41,7,8],.c [10,42,7,9,19,1],.c [7,10,42,9,41,1],.c [7,10,42,9,1,8],.c [7,10,42,9,1,19],.c [7,10,42,3,25,35],.c [7,26,9,1,8,19]],.b 7 [.c [10,42,7,9,41,19],.c [7,10,42,9,41,19],.c [7,10,42,9,41,1],.c [7,10,42,9,41,19],.c [7,10,42,9,41,19],.c [7,10,42,25,35,3],.c [7,26,9,41,19,1]],.b 7 [.c [7,10,42,3,41,8],.c [7,10,42,3,25,8],.c [7,9,10,42,41,1],.c [7,10,42,3,25,33],.c [7,10,42,3,25,2],.c [7,10,42,3,25,33],.c [7,26,3,25,2,17]],.b 7 [.c [7,10,42,9,41,19],.c [7,10,42,8,9,41],.c [7,10,42,9,41,1],.c [7,10,42,9,41,19],.c [7,10,42,9,41,19],.c [7,10,42,25,35,3],.c [7,26,9,41,19,1]],.b 7 [.c [7,10,42,8,9,41],.c [7,10,42,8,9,41],.c [7,10,42,8,1,9],.c [7,10,42,9,41,19],.c [10,42,9,41,19,1],.c [10,42,8,1,19,41],.c [26,7,8,1,9,19]],.b 7 [.c [7,9,10,42,41,19],.c [7,9,10,42,41,19],.c [7,9,10,42,41,1],.c [7,9,10,42,41,19],.c [9,10,41,42,19,1],.c [7,10,42,41,3,33],.c [7,9,26,41,19,1]],.c [7,26,9,19,1,8,18]]
theorem pass024 : Refutes rec024 := from_check rec024 tree024 (by decide +kernel)
def tree026 : Tree := .b 7 [.c [7,10,4,18,9,19],.c [7,10,4,1,9,19],.c [7,10,4,18,1,9],.c [7,10,20,2,3,25],.c [7,10,25,3,2,20],.c [7,26,4,18,1,9]]
theorem pass026 : Refutes rec026 := from_check rec026 tree026 (by decide +kernel)
def tree028 : Tree := .b 5 [.c [5,17,2,3],.c [5,18,1,6],.c [5,19,1,6],.c [5,22,2,3]]
theorem pass028 : Refutes rec028 := from_check rec028 tree028 (by decide +kernel)
def tree048 : Tree := .b 7 [.b 7 [.c [7,8,40,33,9],.c [7,8,40,1,9],.c [7,8,40,33,1],.c [7,8,40,1,9],.c [7,24,1,6,25],.c [7,8,40,1,6]],.b 7 [.c [7,8,40,2,9],.c [7,8,40,1,9],.c [7,8,40,1,6],.c [7,8,40,1,9],.c [7,24,1,6,25],.c [7,8,40,1,6]],.b 7 [.c [7,8,40,9,2],.c [7,8,40,1,9],.c [7,8,40,1,6],.c [7,8,40,9,1],.c [7,24,1,6,18],.c [7,8,40,1,6]],.b 7 [.c [7,8,40,2,9],.c [7,8,40,1,6],.c [7,8,40,2,9],.c [7,8,40,1,9],.c [7,24,1,6,25],.c [7,8,40,1,6]],.c [7,24,1,6,18,25],.b 7 [.c [7,8,40,9,2],.c [7,8,40,9,1],.c [7,8,40,41,9],.c [7,8,40,9,1],.c [7,24,9,1,41],.c [7,8,40,41,1]]]
theorem pass048 : Refutes rec048 := from_check rec048 tree048 (by decide +kernel)
def tree057 : Tree := .b 10 [.c [10,17,2,3],.c [10,18,1,6],.c [10,19,1,6],.c [10,22,2,3]]
theorem pass057 : Refutes rec057 := from_check rec057 tree057 (by decide +kernel)
def tree069 : Tree := .b 6 [.b 6 [.c [6,33,4,5],.c [6,33,1,10],.c [6,1,10,20],.c [6,1,4,26],.c [6,1,4,26]],.b 6 [.c [6,4,5,36],.c [6,1,10,33],.c [6,1,10,33],.c [6,1,4,33],.c [6,4,1,33]],.b 6 [.c [6,4,5,17],.c [6,36,4,5],.c [6,36,1,10],.c [6,4,1,21],.c [6,4,1,21]],.b 6 [.c [6,4,5,17],.c [6,1,10,20],.c [6,1,10,20],.c [6,1,4,33],.c [6,1,4,33]],.b 6 [.c [6,4,5,17],.c [6,4,5,17],.c [6,1,10,18],.c [6,1,4,36],.c [6,1,4,36]]]
theorem pass069 : Refutes rec069 := from_check rec069 tree069 (by decide +kernel)
def tree074 : Tree := .b 7 [.b 7 [.c [7,33,8,5,20],.c [7,33,8,40,1],.c [7,1,10,24,33],.c [7,1,8,26,40],.c [7,1,10,24,33],.c [7,1,8,26,40]],.b 7 [.c [7,8,5,33,20],.c [7,8,1,26,33],.c [7,1,10,24,33],.c [7,1,8,33,40],.c [7,1,10,24,33],.c [7,1,8,21,33]],.b 7 [.c [7,8,5,17,37],.c [7,8,5,17,37],.c [7,1,8,21,33],.c [7,1,8,21,33],.c [7,1,10,33,24],.c [7,8,1,40,33]],.b 7 [.c [7,5,8,17,37],.c [7,5,8,17,37],.c [7,1,10,24,33],.c [7,1,8,20,33],.c [7,1,10,24,33],.c [7,1,8,18,33]],.b 7 [.c [7,8,5,17,37],.c [7,8,5,17,37],.c [7,40,1,33,8],.c [7,8,1,21,33],.c [7,40,1,10,18],.c [7,8,1,21,33]],.b 7 [.c [7,5,8,17,37],.c [7,5,8,17,37],.c [7,1,10,20,33],.c [7,1,8,20,33],.c [7,1,10,18,37],.c [7,1,8,18,37]]]
theorem pass074 : Refutes rec074 := from_check rec074 tree074 (by decide +kernel)
def tree083 : Tree := .b 7 [.c [7,17,2,6,25],.c [7,1,4,9,22],.c [7,1,18,9,22],.c [7,1,18,4,9],.c [7,25,1,18,4]]
theorem pass083 : Refutes rec083 := from_check rec083 tree083 (by decide +kernel)
def tree084 : Tree := .b 7 [.c [7,10,17,2,6,25],.c [7,10,1,4,9,22],.c [7,10,1,18,9,22],.c [7,10,1,18,4,9],.c [7,10,25,1,18,4],.c [7,26,1,18,4,9]]
theorem pass084 : Refutes rec084 := from_check rec084 tree084 (by decide +kernel)
def tree089 : Tree := .b 7 [.b 7 [.c [7,33,8],.c [7,33,1],.c [7,1,8],.c [7,1,33]],.b 7 [.c [7,8,33],.c [7,1,8],.c [7,1,8],.c [7,1,33]],.b 7 [.c [7,4,40],.c [7,8,1],.c [7,1,8],.c [7,1,33]],.b 7 [.c [7,8,40],.c [7,8,1],.c [7,40,1],.c [7,40,1]]]
theorem pass089 : Refutes rec089 := from_check rec089 tree089 (by decide +kernel)
def tree092 : Tree := .b 7 [.b 7 [.c [7,10,42,33],.c [7,10,42,33],.c [7,10,42,1],.c [7,10,42,1],.c [7,26,1,8]],.b 7 [.c [7,10,42,8],.c [7,10,42,1],.c [7,10,42,1],.c [7,10,42,1],.c [7,26,1,8]],.b 7 [.c [7,10,42,4],.c [7,10,42,8],.c [7,10,42,1],.c [7,10,42,1],.c [7,26,1,8]],.b 7 [.c [7,10,42,8],.c [7,10,42,8],.c [7,10,42,40],.c [7,10,42,40],.c [7,26,8,1]],.c [7,26,1,8,18]]
theorem pass092 : Refutes rec092 := from_check rec092 tree092 (by decide +kernel)
def tree099 : Tree := .c [1,2,5,6,7,8,9]
theorem pass099 : Refutes rec099 := from_check rec099 tree099 (by decide +kernel)
def tree113 : Tree := .b 9 [.c [9,17,2,5],.c [9,18,1,10],.c [9,21,1,10],.c [9,26,2,5]]
theorem pass113 : Refutes rec113 := from_check rec113 tree113 (by decide +kernel)
def tree115 : Tree := .c [1,2,6,7,8,9]
theorem pass115 : Refutes rec115 := from_check rec115 tree115 (by decide +kernel)
def tree120 : Tree := .c [1,2,6,7,10]
theorem pass120 : Refutes rec120 := from_check rec120 tree120 (by decide +kernel)
def tree126 : Tree := .c [1,2,7,8,9]
theorem pass126 : Refutes rec126 := from_check rec126 tree126 (by decide +kernel)
def tree145 : Tree := .c [1,3,4,5,7,10]
theorem pass145 : Refutes rec145 := from_check rec145 tree145 (by decide +kernel)
def tree155 : Tree := .b 4 [.c [4,8,7,17,3],.c [4,7,8,1,9],.c [4,23,8,1,9],.c [7,24,1,9,19],.c [4,7,8,25,1]]
theorem pass155 : Refutes rec155 := from_check rec155 tree155 (by decide +kernel)
def tree160 : Tree := .b 5 [.c [5,6,7,8,17,3],.c [5,6,7,8,1,9],.c [5,22,7,8,1,9],.c [5,23,6,8,1,9],.c [5,24,6,7,1,9],.c [5,6,7,8,25,1]]
theorem pass160 : Refutes rec160 := from_check rec160 tree160 (by decide +kernel)
def tree175 : Tree := .c [1,3,6,7,8,10]
theorem pass175 : Refutes rec175 := from_check rec175 tree175 (by decide +kernel)
def tree192 : Tree := .c [1,4,5,7,8,9]
theorem pass192 : Refutes rec192 := from_check rec192 tree192 (by decide +kernel)
def tree193 : Tree := .b 1 [.b 1 [.c [1,7,39,9,41],.c [1,7,39,9,41],.c [1,9,41,23,4],.c [1,7,39,9,41],.c [1,7,39,25,4],.c [1,7,39,9,41]],.b 1 [.c [1,7,39,9,41],.c [1,7,39,9,41],.c [1,9,41,23,5],.c [1,7,39,9,41],.c [1,7,39,25,5],.c [1,7,39,9,41]],.c [1,23,9,4,10,21],.c [1,7,9,24,4,10],.c [1,25,7,4,10,21],.c [1,7,9,26,5,8]]
theorem pass193 : Refutes rec193 := from_check rec193 tree193 (by decide +kernel)
def tree200 : Tree := .b 1 [.c [1,7,24,20,6],.c [1,7,8,4,9],.c [1,23,8,4,9],.c [1,24,7,4,9],.c [1,7,8,25,4]]
theorem pass200 : Refutes rec200 := from_check rec200 tree200 (by decide +kernel)
def tree206 : Tree := .c [1,4,6,8]
theorem pass206 : Refutes rec206 := from_check rec206 tree206 (by decide +kernel)
def tree214 : Tree := .c [1,4,7,10]
theorem pass214 : Refutes rec214 := from_check rec214 tree214 (by decide +kernel)
def tree222 : Tree := .c [1,5,7,8,10]
theorem pass222 : Refutes rec222 := from_check rec222 tree222 (by decide +kernel)
def tree230 : Tree := .c [1,6,8]
theorem pass230 : Refutes rec230 := from_check rec230 tree230 (by decide +kernel)
def tree238 : Tree := .b 5 [.b 5 [.c [5,7,39,8,9,34],.c [5,7,39,8,2,9],.c [5,7,39,9,2,8],.c [5,7,39,2,8,9],.c [5,23,2,8,9,34],.c [5,7,39,2,9,24],.c [5,7,39,2,8,25]],.b 5 [.c [5,7,39,8,9,41],.c [5,7,39,8,9,2],.c [5,7,39,9,2,8],.c [5,7,39,2,8,9],.c [5,23,8,2,9,41],.c [5,7,39,9,2,41],.c [5,7,39,8,2,20]],.b 5 [.c [5,7,39,8,9,40],.c [5,7,39,8,2,9],.c [5,7,39,8,9,2],.c [5,7,39,8,40,34],.c [5,23,8,2,9,40],.c [5,7,39,9,2,19],.c [5,7,39,8,2,40]],.b 5 [.c [5,7,39,8,9,40],.c [5,7,39,9,8,2],.c [5,7,39,8,9,2],.c [5,7,39,8,40,41],.c [5,23,8,2,9,40],.c [5,7,39,9,2,41],.c [5,7,39,8,2,40]],.b 5 [.c [5,7,39,8,9,40],.c [5,7,39,8,9,2],.c [5,7,39,9,41,34],.c [5,7,39,8,40,34],.c [5,39,8,2,9,40],.c [7,39,5,9,2,19],.c [7,39,5,25,24,4]],.b 5 [.c [5,7,39,8,9,40],.c [5,7,39,8,9,2],.c [5,7,39,40,41,9],.c [5,7,39,8,40,34],.c [5,23,8,2,9,40],.c [5,7,39,40,41,9],.c [7,39,8,2,40,34]],.b 5 [.c [5,7,39,9,8,40],.c [5,7,39,9,8,2],.c [5,7,39,9,41,40],.c [5,7,39,41,40,8],.c [23,5,9,2,8,20],.c [7,39,9,2,41,40],.c [7,39,41,40,8,2]]]
theorem pass238 : Refutes rec238 := from_check rec238 tree238 (by decide +kernel)
def tree254 : Tree := .b 7 [.b 7 [.c [7,10,42,34,8],.c [7,10,42,2,8],.c [7,10,42,34,2],.c [7,10,42,2,8],.c [7,10,42,2,6],.c [7,26,2,6,24]],.b 7 [.c [7,10,42,3,8],.c [7,10,42,2,8],.c [7,10,42,2,6],.c [7,10,42,2,8],.c [7,10,42,2,6],.c [7,26,2,6,24]],.b 7 [.c [7,10,42,8,3],.c [7,10,42,2,8],.c [7,10,42,2,6],.c [7,10,42,8,2],.c [7,10,42,2,6],.c [7,26,2,6,19]],.b 7 [.c [7,10,42,3,8],.c [7,10,42,2,6],.c [7,10,42,3,8],.c [7,10,42,2,8],.c [7,10,42,2,6],.c [7,26,2,6,24]],.b 7 [.c [7,10,42,8,3],.c [7,10,42,8,2],.c [7,10,42,40,8],.c [7,10,42,8,2],.c [7,10,42,40,2],.c [7,26,8,2,40]],.c [7,26,2,6,19,24]]
theorem pass254 : Refutes rec254 := from_check rec254 tree254 (by decide +kernel)
def tree259 : Tree := .c [2,3,5,6,7]
theorem pass259 : Refutes rec259 := from_check rec259 tree259 (by decide +kernel)
def tree261 : Tree := .b 5 [.c [5,7,8,18,3,6],.c [5,7,8,19,2,9],.c [5,7,8,22,2,9],.c [5,23,8,2,9,19],.c [5,24,7,2,9,19],.c [5,7,8,25,3,6]]
theorem pass261 : Refutes rec261 := from_check rec261 tree261 (by decide +kernel)
def tree265 : Tree := .b 7 [.b 7 [.c [7,34,37,5,26],.c [7,2,9,10,21],.c [7,2,9,10,21],.c [7,2,9,5,26],.c [7,2,5,26,37],.c [7,2,9,5,26]],.b 7 [.c [7,5,9,26,37],.c [7,2,9,10,21],.c [7,2,9,10,21],.c [7,2,9,5,26],.c [7,2,5,26,37],.c [7,5,2,9,26]],.c [7,21,10,18,3,25],.b 7 [.c [7,5,6,26,19],.c [7,2,9,10,21],.c [7,10,2,9,21],.c [7,2,9,5,26],.c [7,2,5,26,19],.c [7,2,9,5,26]],.b 7 [.c [7,9,5,26,37],.c [7,9,2,10,21],.c [7,9,2,10,21],.c [7,9,2,5,26],.c [7,41,37,5,26],.c [7,9,2,5,26]],.c [7,26,5,18,6,25]]
theorem pass265 : Refutes rec265 := from_check rec265 tree265 (by decide +kernel)
def tree274 : Tree := .c [2,3,5,7,9,10]
theorem pass274 : Refutes rec274 := from_check rec274 tree274 (by decide +kernel)
def tree284 : Tree := .c [2,3,6,7,8,10]
theorem pass284 : Refutes rec284 := from_check rec284 tree284 (by decide +kernel)
def tree294 : Tree := .c [2,3,7,10]
theorem pass294 : Refutes rec294 := from_check rec294 tree294 (by decide +kernel)
def tree298 : Tree := .b 5 [.c [5,6,7,18,4],.c [5,6,7,2,8],.c [5,22,7,2,8],.c [5,23,6,2,8],.c [5,6,7,24,2]]
theorem pass298 : Refutes rec298 := from_check rec298 tree298 (by decide +kernel)
def tree301 : Tree := .b 6 [.b 6 [.c [6,7,39,34,8],.c [6,7,39,34,2],.c [6,7,39,2,8],.c [6,23,2,8,34],.c [6,7,39,2,10],.c [6,7,39,2,8]],.b 6 [.c [6,7,39,8,5],.c [6,7,39,2,10],.c [6,7,39,2,8],.c [6,23,2,8,34],.c [6,7,39,2,10],.c [6,7,39,8,2]],.b 6 [.c [6,7,39,5,8],.c [6,7,39,2,10],.c [6,7,39,2,8],.c [6,23,2,8,34],.c [6,7,39,2,10],.c [6,7,39,2,8]],.b 6 [.c [6,7,39,8,5],.c [6,7,39,34,40],.c [6,7,39,2,8],.c [6,39,2,8,34],.c [6,7,39,2,10],.c [6,7,39,2,8]],.b 6 [.c [6,7,39,8,5],.c [6,7,39,40,8],.c [6,7,39,8,2],.c [6,23,8,2,40],.c [6,7,39,40,2],.c [6,7,39,8,2]],.b 6 [.c [6,7,39,5,8],.c [6,7,39,5,8],.c [6,7,39,2,8],.c [6,23,2,10,24],.c [6,7,39,2,10],.c [6,7,39,2,8]]]
theorem pass301 : Refutes rec301 := from_check rec301 tree301 (by decide +kernel)
def tree307 : Tree := .b 6 [.c [6,18,4,5],.c [6,20,2,10],.c [6,21,2,10],.c [6,26,4,5]]
theorem pass307 : Refutes rec307 := from_check rec307 tree307 (by decide +kernel)
def tree318 : Tree := .b 2 [.b 2 [.c [2,36],.c [21,2],.c [4,5]],.b 2 [.c [20,2],.c [2,37],.c [5,4]],.c [2,20,21]]
theorem pass318 : Refutes rec318 := from_check rec318 tree318 (by decide +kernel)
def tree320 : Tree := .c [2,4,6,7]
theorem pass320 : Refutes rec320 := from_check rec320 tree320 (by decide +kernel)
def tree338 : Tree := .c [2,5,6,7,8,10]
theorem pass338 : Refutes rec338 := from_check rec338 tree338 (by decide +kernel)
def tree346 : Tree := .c [2,5,7,8,10]
theorem pass346 : Refutes rec346 := from_check rec346 tree346 (by decide +kernel)
def tree354 : Tree := .c [2,7,8,9]
theorem pass354 : Refutes rec354 := from_check rec354 tree354 (by decide +kernel)
def tree361 : Tree := .b 3 [.c [3,5,7,20,6],.c [3,21,7,4,9],.c [3,5,7,4,9],.c [3,23,5,4,9],.c [3,5,7,25,4]]
theorem pass361 : Refutes rec361 := from_check rec361 tree361 (by decide +kernel)
def tree364 : Tree := .b 5 [.b 5 [.c [5,9,41,35],.c [5,3,8,9],.c [5,3,8,9],.c [5,3,9,41],.c [5,3,8,25]],.c [5,9,3,8,20],.c [5,9,19,4,24],.b 5 [.c [5,8,9,41],.c [5,8,3,9],.c [5,8,3,9],.c [5,9,41,40],.c [5,8,3,25]],.c [5,25,19,24,4]]
theorem pass364 : Refutes rec364 := from_check rec364 tree364 (by decide +kernel)
def tree367 : Tree := .b 3 [.c [3,5,20,6],.c [3,21,4,9],.c [3,5,4,9],.c [3,5,25,4]]
theorem pass367 : Refutes rec367 := from_check rec367 tree367 (by decide +kernel)
def tree376 : Tree := .c [3,4,5,9]
theorem pass376 : Refutes rec376 := from_check rec376 tree376 (by decide +kernel)
def tree392 : Tree := .c [3,5,7]
theorem pass392 : Refutes rec392 := from_check rec392 tree392 (by decide +kernel)
def tree400 : Tree := .c [3,6,8,10]
theorem pass400 : Refutes rec400 := from_check rec400 tree400 (by decide +kernel)
def tree404 : Tree := .b 7 [.c [7,9,22,21,10,24],.c [7,9,22,21,4,10],.c [7,9,4,10,21,24],.c [7,9,22,24,4,10],.c [7,25,6,5,8,26],.c [7,9,22,4,21,24]]
theorem pass404 : Refutes rec404 := from_check rec404 tree404 (by decide +kernel)
def tree418 : Tree := .c [4,6,8]
theorem pass418 : Refutes rec418 := from_check rec418 tree418 (by decide +kernel)
def tree420 : Tree := .b 8 [.c [8,10,20,6],.c [8,10,4,9],.c [8,10,25,4],.c [8,26,4,9]]
theorem pass420 : Refutes rec420 := from_check rec420 tree420 (by decide +kernel)
def tree429 : Tree := .c [4,8,10]
theorem pass429 : Refutes rec429 := from_check rec429 tree429 (by decide +kernel)
def tree437 : Tree := .c [5,6,7,9,10]
theorem pass437 : Refutes rec437 := from_check rec437 tree437 (by decide +kernel)
def tree445 : Tree := .c [5,6,10]
theorem pass445 : Refutes rec445 := from_check rec445 tree445 (by decide +kernel)
def tree453 : Tree := .c [7,9,10]
theorem pass453 : Refutes rec453 := from_check rec453 tree453 (by decide +kernel)
theorem passBatch7 : ∀ b ∈ batch7, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass001,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass008,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass019,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass021,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass024,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass026,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass028,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass048,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass057,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass069,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass074,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass083,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass084,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass089,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass092,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass099,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass113,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass115,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass120,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass126,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass145,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass155,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass160,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass175,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass192,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass193,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass200,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass206,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass214,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass222,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass230,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass238,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass254,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass259,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass261,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass265,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass274,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass284,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass294,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass298,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass301,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass307,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass318,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass320,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass338,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass346,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass354,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass361,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass364,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass367,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass376,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass392,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass400,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass404,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass418,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass420,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass429,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass437,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass445,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass453,?_⟩
  simp

end RationalSparse.Range
